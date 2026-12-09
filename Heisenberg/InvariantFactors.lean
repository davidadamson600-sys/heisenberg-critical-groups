import Heisenberg.TorsionCounts
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic

namespace Heisenberg

private def splitIndices {ι : Type*} (P : ι → Prop) [DecidablePred P]
    (X : ι → Type*) [∀ i, AddCommGroup (X i)] :
    ((i : ι) → X i) ≃+ ((i : {i // P i}) → X i.val) × ((i : {i // ¬P i}) → X i.val) :=
  { Equiv.piEquivPiSubtypeProd P X with map_add' := fun _ _ => rfl }

private noncomputable def collect {ι : Type*} [Fintype ι] (n : ι → ℕ) (N : ℕ)
    (h : ∀ i, n i = N) :
    ((i : ι) → ZMod (n i)) ≃+ (Fin (Fintype.card ι) → ZMod N) :=
  (AddEquiv.piCongrRight (fun i => (ZMod.ringEquivCongr (h i)).toAddEquiv)).trans
    (AddEquiv.arrowCongr (Fintype.equivFin ι) (AddEquiv.refl _))

private theorem finite_cyclic_coordinates {p : ℕ} [hp : Fact p.Prime] (G : Type*)
    [AddCommGroup G] [Finite G] (hann : ∀ x : G, p^3 • x = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ), (∀ i, 1 < n i) ∧
      Nonempty (G ≃+ ((i : ι) → ZMod (n i))) := by
  classical
  letI := Fintype.ofFinite G
  let ι := Fin (Fintype.card G)
  let b := Pi.basisFun ℤ ι
  let enum := (Fintype.equivFin G).symm
  let f := b.constr ℤ (fun i => enum i)
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨i,hi⟩ := enum.surjective g
    exact ⟨b i,(b.constr_basis ℤ (fun j => enum j) i).trans hi⟩
  let m : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := (p^3 : ℕ) • LinearMap.id
  have hm (x : ι → ℤ) : m x ∈ LinearMap.ker f := by
    change f (p^3 • x) = 0
    rw [map_nsmul, hann]
  let j := m.codRestrict (LinearMap.ker f) hm
  have hj : Function.Injective j := by
    intro x y h
    funext i
    have hv := congrArg (fun z : LinearMap.ker f => z.val i) h
    change (p^3:ℕ) • x i = (p^3:ℕ) • y i at hv
    simp only [nsmul_eq_mul] at hv
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (pow_ne_zero 3 hp.out.ne_zero)) hv
  have hd : Module.finrank ℤ (LinearMap.ker f) = Module.finrank ℤ (ι → ℤ) :=
    le_antisymm (LinearMap.ker f).finrank_le (LinearMap.finrank_le_finrank_of_injective hj)
  let n (i : ι) := (Submodule.smithNormalFormCoeffs b hd i).natAbs
  let E : G ≃+ ((i : ι) → ZMod (n i)) :=
    (f.quotKerEquivOfSurjective hf).symm.toAddEquiv.trans ((LinearMap.ker f).quotientEquivPiZMod b hd)
  let I := {i : ι // n i ≠ 1}
  let J := {i : ι // ¬n i ≠ 1}
  let S := splitIndices (fun i => n i ≠ 1) (fun i => ZMod (n i))
  have un (i : J) : Subsingleton (ZMod (n i.val)) := by
    have e : n i.val = 1 := by simpa using i.property
    rw [e]
    infer_instance
  letI (i : J) : Subsingleton (ZMod (n i.val)) := un i
  let drop : (((i : I) → ZMod (n i.val)) × ((i : J) → ZMod (n i.val))) ≃+ ((i : I) → ZMod (n i.val)) :=
    { toFun := Prod.fst, invFun := fun v => (v,0), right_inv := fun _ => rfl,
      left_inv := fun v => Prod.ext rfl (Subsingleton.elim _ _), map_add' := fun _ _ => rfl }
  refine ⟨I,inferInstance,fun i => n i.val,?_,⟨(E.trans S).trans drop⟩⟩
  intro i
  have h0 : n i.val ≠ 0 := Int.natAbs_ne_zero.mpr (Submodule.smithNormalFormCoeffs_ne_zero b hd i.val)
  have h1 : n i.val ≠ 1 := i.property
  change 1 < n i.val
  omega

/-- The three possible primary layers are exhaustive for a finite abelian group
annihilated by p³. The conclusion is a genuine additive equivalence. -/
theorem three_layers_of_annihilator {p : ℕ} [hp : Fact p.Prime] (G : Type*) [AddCommGroup G]
    [Finite G] (hann : ∀ x : G, p^3 • x = 0) :
    ∃ a b c : ℕ, Nonempty (G ≃+ Layers p a b c) := by
  classical
  obtain ⟨ι,_,n,hn,⟨E⟩⟩ := finite_cyclic_coordinates G hann
  have hd (i : ι) : n i ∣ p^3 := by
    let f : (j : ι) → ZMod (n j) := fun _ => 1
    have h1 : p^3 • f = 0 := by
      have h := congrArg E (hann (E.symm f))
      simpa only [map_nsmul, AddEquiv.apply_symm_apply, map_zero] using h
    have h2 : p^3 • (1 : ZMod (n i)) = 0 := congrFun h1 i
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using h2)
  have possibilities (i : ι) : n i = p ∨ n i = p^2 ∨ n i = p^3 := by
    obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp.out).mp (hd i)
    have hpos := hn i
    interval_cases k <;> simp_all
  let I := {i : ι // n i = p}
  let J := {i : ι // n i ≠ p}
  let J₂ := {i : J // n i.val = p^2}
  let J₃ := {i : J // n i.val ≠ p^2}
  let split₁ := splitIndices (fun i => n i = p) (fun i => ZMod (n i))
  let split₂ := splitIndices (fun i : J => n i.val = p^2) (fun i => ZMod (n i.val))
  let e₁ := collect (fun i : I => n i.val) p (fun i => i.property)
  let e₂ := collect (fun i : J₂ => n i.val.val) (p^2) (fun i => i.property)
  let e₃ := collect (fun i : J₃ => n i.val.val) (p^3) (fun i =>
    ((possibilities i.val.val).resolve_left i.val.property).resolve_left i.property)
  exact ⟨Fintype.card I, Fintype.card J₂, Fintype.card J₃,
    ⟨(E.trans split₁).trans (e₁.prodCongr (split₂.trans (e₂.prodCongr e₃)))⟩⟩

/-- Three torsion counts recover all three multiplicities once the exponent bound holds. -/
theorem layers_iff_counts {p : ℕ} [hp : Fact p.Prime] (G : Type*) [AddCommGroup G] [Finite G]
    (hann : ∀ x : G, p^3 • x = 0) (a b c : ℕ) :
    Nonempty (G ≃+ Layers p a b c) ↔
      Nat.card (Killed (p^1) G) = p^(a+b+c) ∧
      Nat.card (Killed (p^2) G) = p^(a+2*b+2*c) ∧
      Nat.card (Killed (p^3) G) = p^(a+2*b+3*c) := by
  have profile (i j l : ℕ) (e : G ≃+ Layers p i j l) (r : ℕ) :
      Nat.card (Killed (p^r) G) = p^(min r 1*i + min r 2*j + min r 3*l) :=
    (Nat.card_congr (killedCongr (p^r) e)).trans (killed_layers_card p r i j l)
  constructor
  · rintro ⟨e⟩
    exact ⟨by simpa using profile _ _ _ e 1, by simpa using profile _ _ _ e 2,
      by simpa using profile _ _ _ e 3⟩
  · obtain ⟨i,j,l,⟨e⟩⟩ := three_layers_of_annihilator G hann
    rintro ⟨h₁,h₂,h₃⟩
    have h₁' := Nat.pow_right_injective hp.out.one_lt (h₁.symm.trans (profile _ _ _ e 1))
    have h₂' := Nat.pow_right_injective hp.out.one_lt (h₂.symm.trans (profile _ _ _ e 2))
    have h₃' := Nat.pow_right_injective hp.out.one_lt (h₃.symm.trans (profile _ _ _ e 3))
    simp at h₁' h₂' h₃'
    have ei : i=a := by omega
    have ej : j=b := by omega
    have el : l=c := by omega
    exact ⟨ei ▸ ej ▸ el ▸ e⟩

end Heisenberg
