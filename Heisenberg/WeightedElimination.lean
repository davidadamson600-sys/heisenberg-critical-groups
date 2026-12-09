import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
A perturbation lemma for residue-rank calculations. Over a commutative ring
with a nilpotent element π, an entry of order strictly above the average
of its two diagonal orders cannot change the kernel size. The proof only
divides by units and extracts witnesses to divisibility.
-/

namespace Heisenberg.WeightedElimination

variable {R ι : Type*} [CommRing R] [Fintype ι]

abbrev Null (a : R) := {x : R // a*x = 0}

abbrev Kernel (A : ι → ι → R) :=
  {x : ι → R // ∀ i, (∑ j, A i j * x j) = 0}

/-- The strict comparison is on twice the order. -/
def bound (d e : ℕ) := (d+e)/2+1

structure Controlled (π : R) (e : ι → ℕ) (A : ι → ι → R) : Prop where
  diag : ∀ i, ∃ u : Rˣ, A i i = π^(e i) * u
  off : ∀ i j, i ≠ j → π^(bound (e i) (e j)) ∣ A i j

private theorem divide_pivot {a b π : R} {d n : ℕ} (u : Rˣ)
    (ha : a = π^d * u) (hb : π^n ∣ b) (hle : d ≤ n) :
    ∃ c : R, b = c*a ∧ π^(n-d) ∣ c := by
  obtain ⟨x,rfl⟩ := hb
  refine ⟨π^(n-d)*(x*↑(u⁻¹)),?_,dvd_mul_right _ _⟩
  rw [ha]
  calc
    π^n*x = (π^(n-d)*π^d)*x := by rw [←pow_add,Nat.sub_add_cancel hle]
    _ = (π^(n-d)*(x*↑(u⁻¹)))*(π^d*↑u) := by
      calc
        _ = (π^(n-d)*π^d)*x*(↑(u⁻¹)*↑u) := by simp
        _ = _ := by ring

theorem perturb {a b π : R} {e : ℕ} (hπ : IsNilpotent π)
    (ha : ∃ u : Rˣ, a = π^e * u) (hb : π^(e+1) ∣ b) :
    ∃ u : Rˣ, a-b = π^e * u := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have hn : IsNilpotent (-(π*v)) := ((Commute.all _ _).isNilpotent_mul_left hπ).neg
  obtain ⟨w,hw⟩ := hn.isUnit_add_left_of_commute u.isUnit (Commute.all _ _)
  exact ⟨w,by rw [hw,hu,hv,pow_succ]; ring⟩

variable [DecidableEq ι]

private def schur (A : ι → ι → R) (k : ι) (b : {i // i ≠ k} → R)
    (i j : {i // i ≠ k}) : R := A i.val j.val - b i * A k j.val

private def shear {J : Type*} [Fintype J] (c : J → R) :
    R × (J → R) ≃ R × (J → R) where
  toFun x := ⟨x.1 + ∑ j, c j*x.2 j,x.2⟩
  invFun x := ⟨x.1 - ∑ j, c j*x.2 j,x.2⟩
  left_inv x := by simp
  right_inv x := by simp

private def split (A : ι → ι → R) (k : ι) (b c : {i // i ≠ k} → R)
    (hb : ∀ i, A i.val k = b i * A k k) (hc : ∀ j, A k j.val = c j * A k k) :
    Kernel A ≃ Null (A k k) × Kernel (schur A k b) := by
  let e := (Equiv.funSplitAt k R).trans (shear c)
  refine (Equiv.subtypeEquiv e ?_).trans Equiv.subtypeProdEquivProd
  intro x
  let f := fun i => ∑ j, A i j * x j
  have row (i : ι) : f i = A i k*x k + ∑ j : {j // j ≠ k}, A i j.val*x j.val := by
    unfold f
    rw [← (Equiv.optionSubtypeNe k).sum_comp,Fintype.sum_option]
    rfl
  have base : A k k * (e x).1 = f k := by
    change A k k * (x k + ∑ j, c j*x j.val) = _
    rw [row,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hc]
    ring
  have rest (i : {i // i ≠ k}) :
      (∑ j, schur A k b i j * (e x).2 j) = f i.val - b i * f k := by
    change (∑ j : {j // j ≠ k}, (A i.val j.val-b i*A k j.val)*x j.val) = _
    simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum]
    rw [row,row k,hb]
    ring
  change (∀ i, f i=0) ↔ A k k * (e x).1=0 ∧ ∀ i, (∑ j, schur A k b i j * (e x).2 j) = 0
  rw [base]
  simp_rw [rest]
  constructor
  · exact fun h => ⟨h k,fun i => by rw [h,h,mul_zero,sub_zero]⟩
  · rintro ⟨h,hh⟩ i
    by_cases hi : i=k
    · exact hi.symm ▸ h
    · simpa only [h,mul_zero,sub_zero] using hh ⟨i,hi⟩

private theorem reduce {π : R} (hπ : IsNilpotent π) {e : ι → ℕ} {A : ι → ι → R}
    (h : Controlled π e A) (k : ι) (hk : ∀ j, e k ≤ e j) :
    ∃ A' : {i // i ≠ k} → {i // i ≠ k} → R, Controlled π (fun i => e i.val) A' ∧
      Nonempty (Kernel A ≃ Null (π^e k) × Kernel A') := by
  obtain ⟨u,hu⟩ := h.diag k
  have bound_left (i : {i // i ≠ k}) := divide_pivot u hu
    (h.off i.val k i.property) (by unfold bound; have := hk i.val; omega)
  have bound_right (j : {j // j ≠ k}) := divide_pivot u hu
    (h.off k j.val (Ne.symm j.property)) (by unfold bound; have := hk j.val; omega)
  choose b hb hb' using bound_left
  choose c hc hc' using bound_right
  have fill (i j : {i // i ≠ k}) :
      π^(bound (e i.val) (e j.val)) ∣ b i * A k j.val := by
    refine dvd_trans ?_ (mul_dvd_mul (hb' i) (h.off k j.val (Ne.symm j.property)))
    rw [←pow_add]
    apply pow_dvd_pow
    unfold bound
    omega
  refine ⟨schur A k b,⟨?_,?_⟩,?_⟩
  · intro i
    apply perturb hπ (h.diag i.val)
    simpa only [show bound (e i.val) (e i.val)=e i.val+1 by unfold bound; omega] using fill i i
  · intro i j hij
    exact dvd_sub (h.off i.val j.val (fun h => hij (Subtype.ext h))) (fill i j)
  · have he : Null (A k k) ≃ Null (π^e k) := Equiv.subtypeEquivRight (fun x => by
      rw [hu,mul_comm _ (u:R),mul_assoc]
      exact u.isUnit.mul_right_eq_zero)
    exact ⟨(split A k b c hb hc).trans (Equiv.prodCongr he (Equiv.refl _))⟩

/-- Strictly higher order off-diagonal terms preserve the diagonal kernel,
even when the smallest diagonal coefficient is a zero divisor. -/
theorem kernel_equiv {π : R} (hπ : IsNilpotent π) (e : ι → ℕ) (A : ι → ι → R)
    (h : Controlled π e A) :
    Nonempty (Kernel A ≃ ((i : ι) → Null (π^(e i)))) := by
  induction hcard : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl empty =>
      letI : IsEmpty ι := empty
      have he : ∀ x : ι → R, ∀ i, (∑ j, A i j * x j) = 0 := fun _ i => isEmptyElim i
      exact ⟨{ toFun := fun _ i => isEmptyElim i
               invFun := fun _ => ⟨0,he _⟩
               left_inv := fun x => Subtype.ext (funext fun i => isEmptyElim i)
               right_inv := fun _ => funext fun i => isEmptyElim i }⟩
    | inr nonempty =>
      obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
      obtain ⟨A',h',⟨f⟩⟩ := reduce hπ h k (fun j => hk j (Finset.mem_univ j))
      have hn : Fintype.card {i // i ≠ k} < n := by
        have hp := Fintype.card_pos (α := ι)
        simp [Fintype.card_subtype_compl]
        omega
      obtain ⟨g⟩ := ih _ hn (fun i => e i.val) A' h' rfl
      exact ⟨(f.trans (Equiv.prodCongr (Equiv.refl _) g)).trans
        (Equiv.piSplitAt k (fun i => Null (π^e i))).symm⟩

theorem kernel_card {π : R} (hπ : IsNilpotent π) (e : ι → ℕ) (A : ι → ι → R)
    (h : Controlled π e A) :
    Nat.card (Kernel A) = ∏ i, Nat.card (Null (π^e i)) := by
  obtain ⟨f⟩ := kernel_equiv hπ e A h
  rw [Nat.card_congr f,Nat.card_pi]

end Heisenberg.WeightedElimination
