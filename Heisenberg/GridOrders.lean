import Heisenberg.GridEigen
import Heisenberg.NonlinearPerturbation

namespace Heisenberg.ScaledGrid

open IsLocalRing NonlinearPerturbation

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsLocalRing R]

/-- Determination of the exact power of h by an equality at higher precision. -/
theorem power_from_jet {h : R} (hρ : residue R h=0) {n j : ℕ} (hj : j<n)
    (r : R) (c : Jet h n) (hc : jetResidue h hρ (Nat.zero_lt_of_lt hj) c ≠ 0)
    (hr : reduce h n r = (reduce h n h)^j*c) :
    ∃ u : R, IsUnit u ∧ r=h^j*u := by
  obtain ⟨a,rfl⟩ := (Ideal.Quotient.mk_surjective (I:=cut h n)) c
  change residue R a ≠ 0 at hc
  change reduce h n r = (reduce h n h)^j*reduce h n a at hr
  rw [←map_pow,←map_mul,reduce_eq] at hr
  obtain ⟨v,hv⟩ := hr
  refine ⟨a+h^(n-j)*v,?_,?_⟩
  · apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_add,map_mul,map_pow,hρ,zero_pow (by omega : n-j≠0),zero_mul,add_zero]
    exact hc
  · rw [mul_add,←mul_assoc,←pow_add,Nat.add_sub_of_le hj.le]
    exact eq_add_of_sub_eq' hv

/-- Unit-normalized powers of the two possible first nonzero coefficients. -/
theorem root_orders {h : R} (hρ : residue R h=0)
    (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (φ : ResidueField R →+* Jet h 7) (hφ : ∀ x, jetResidue h hρ (by decide : 0<7) (φ x)=x)
    (r : R) (a c : ResidueField R)
    (hr : reduce h 7 r = speed (reduce h 7 h)^2 *
      (eta (reduce h 7 h)^2*φ a+eta (reduce h 7 h)^6*φ c)) :
    (a≠0 → ∃ u : R, IsUnit u ∧ r=h^2*u) ∧
    (a=0 → c≠0 → ∃ u : R, IsUnit u ∧ r=h^6*u) ∧
    (a=0 → c=0 → h^7 ∣ r) := by
  let b := reduce h 7 h
  let ρ := jetResidue h hρ (by decide : 0<7)
  change ∀ x, ρ (φ x)=x at hφ
  have hb : ρ b=0 := hρ
  have hs : ρ (speed b) = 1 := speed_residue (map_factorial_units (reduce h 7) hu) b ρ hb
  change reduce h 7 r = speed b^2 * (eta b^2*φ a+eta b^6*φ c) at hr
  refine ⟨fun ha => ?_,fun ha hc => ?_,fun ha hc => ?_⟩
  · apply power_from_jet hρ (by decide : 2<7) r
      (speed b^4*φ a+b^4*speed b^8*φ c)
    · change ρ _ ≠ 0
      simp only [map_add,map_mul,map_pow,hs,hb,hφ,one_pow,one_mul,zero_pow (by decide : (4:ℕ) ≠ 0),
        zero_mul,add_zero]
      exact ha
    · rw [hr]
      change _ = b^2 * _
      unfold eta
      ring
  · apply power_from_jet hρ (by decide : 6<7) r (speed b^8*φ c)
    · change ρ _ ≠ 0
      rw [map_mul,map_pow,hs,one_pow,one_mul,hφ]
      exact hc
    · rw [hr,ha,map_zero,mul_zero,zero_add]
      change _ = b^6 * _
      unfold eta
      ring
  · rw [ha,hc,map_zero,mul_zero,mul_zero,add_zero,mul_zero] at hr
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hr)

theorem kappa_relation {k : Type*} [Field k] (ω κ : k)
    (hω : ω^2+ω+1 = 0) (hn : κ*(ω^2-ω)=1) : 3*κ^2+1=0 := by
  have h : (ω^2-ω)^2 = -3 := by linear_combination (ω^2 - 3*ω + 3)*hω
  have e := congrArg (fun x : k => x^2) hn
  dsimp only at e
  rw [mul_pow,h,one_pow] at e
  linear_combination -e

end Heisenberg.ScaledGrid
