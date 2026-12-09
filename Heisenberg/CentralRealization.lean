import Heisenberg.CentralRank
import Heisenberg.CentralCharacter
import Heisenberg.AbelianPairing

/-!
# Realizing the filtration over the integral cyclotomic order

Only additive descent is needed on the weight-zero lattice. All scalar lifts
are ordinary nonnegative integers. Even the division by two in the column
relation takes place exclusively in the residue field.
-/

namespace Heisenberg.CentralRank

open Symbol CentralCharacter AbelianValuation Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime] {O L V : Type*} [CommRing O] [AddCommGroup L]
  [AddCommGroup V] [Module (ZMod p) V]

theorem digits_order (p : ℕ) [Fact p.Prime] (a : Order p) :
    ∃ c : ZMod p, ∃ b : Order p, a=(c.val : Order p)+(χ p 1-1)*b := by
  obtain ⟨V,rfl⟩ := Ideal.Quotient.mk_surjective a
  let c : ZMod p := ((V.eval 1:ℤ):ZMod p)
  have h : (p:ℤ) ∣ (V-(c.val : ℤ[X])).eval 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [eval_sub,eval_natCast,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact sub_self c
  obtain ⟨b,hb⟩ := AbelianPairing.uniformizer_dvd_of_residue _ h
  refine ⟨c,b,?_⟩
  rw [χ_one,←hb,map_sub,map_natCast]
  exact (add_sub_cancel _ _).symm

theorem divides_prime (p : ℕ) [Fact p.Prime] : (χ p 1-1) ∣ (p : Order p) := by
  rw [χ_one]
  simpa using AbelianPairing.uniformizer_dvd_of_residue (p:=p) (p:ℤ[X]) (by simp)

omit [Module (ZMod p) V] in
/-- Factor a homomorphism through an arbitrary map of lattices whose kernel
it kills. Values away from the image are defined to be zero. -/
theorem factor_rows {U : Type*} [AddCommGroup U] (g : L →ₗ[ℤ] U) (f : L →ₗ[ℤ] V)
    (hker : ∀ x, g x=0 → f x=0) :
    ∃ q : U → V, (∀ x, q (g x)=f x) ∧ ∀ u, u ∉ Set.range g → q u=0 := by
  classical
  let q (u : U) := if h : u ∈ Set.range g then f h.choose else 0
  refine ⟨q,?_,fun u hu => dif_neg hu⟩
  intro x
  have h : g x ∈ Set.range g := ⟨x,rfl⟩
  simp only [q,dif_pos h]
  have hz := hker (h.choose - x) (by rw [map_sub,h.choose_spec,sub_self])
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans hz)

theorem realize (hp : 5 ≤ p) (ψ : AddChar (ZMod p) O) (t : ZMod p)
    (F : Form (ZMod p) V) (m : O) (g : L →ₗ[ℤ] BlockOp p O)
    (hg : ∀ x, W ψ 0 (g x)) (onto : ∀ u, W ψ 0 u → ∃ x, g x=u)
    (f : L →ₗ[ℤ] V) (hf : Function.Surjective f) (hker : ∀ x, g x=0 → f x=0)
    (hrel : ∀ x r, W ψ 0 r → g x=r*relation ψ t m → F (f x)=0)
    (digits : ∀ a : O, ∃ c : ZMod p, ∃ b : O, a=(c.val:O)+(ψ 1-1)*b)
    (hpdiv : (ψ 1-1) ∣ (p:O)) :
    ∃ D : Realization ψ t F, D.m=m ∧ ∀ x, D.q (g x)=f x := by
  obtain ⟨q,hq,hz⟩ := factor_rows g f hker
  obtain ⟨b,hb⟩ := hpdiv
  have hodd := Nat.Prime.mod_two_eq_one_iff_ne_two.mpr (show p≠2 by omega)
  have hhalf : ((p+1)/2)*2=p+1 := by omega
  refine ⟨{ q := q
            lift := fun c => c.val
            half := ↑((p+1)/2)
            half_spec := ⟨b,?_⟩
            digits := digits
            add := ?_
            scalar := ?_
            span := ?_
            m := m
            annihilate := ?_ },rfl,hq⟩
  · rw [←hb,add_comm 1]
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → O) hhalf
  · intro u v hu hv
    obtain ⟨x,rfl⟩ := onto u hu
    obtain ⟨y,rfl⟩ := onto v hv
    rw [←map_add,hq,hq,hq,map_add]
  · intro c u hu
    obtain ⟨x,rfl⟩ := onto u hu
    rw [Nat.cast_smul_eq_nsmul,←map_nsmul,hq,hq,map_nsmul,
      ←Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]
  · apply top_unique
    intro w _
    obtain ⟨x,rfl⟩ := hf w
    exact Submodule.subset_span ⟨g x,hg x,hq x⟩
  · intro r hr
    by_cases h : r*relation ψ t m ∈ Set.range g
    · obtain ⟨x,hx⟩ := h
      rw [←hx,hq]
      exact hrel x r hr hx
    · rw [hz _ h,map_zero]

end

end Heisenberg.CentralRank
