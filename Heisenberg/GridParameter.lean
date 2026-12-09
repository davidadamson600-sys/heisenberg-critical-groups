import Heisenberg.TruncatedBCH
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Change of the uniformizer through degree nine

The square root of log(1+h²)/h² is represented without a division by h. The
scalar identities hold over every coefficient ring with the indicated small
factorials invertible, including the nonreduced rings used for the jets.
-/

namespace Heisenberg.ScaledGrid

open TruncatedBCH

variable {R : Type*} [CommRing R]

noncomputable def speed (h : R) : R :=
  Ring.inverse (384:R) * (384-96*h^2+52*(h^2)^2-35*(h^2)^3)

noncomputable def eta (h : R) : R := h * speed h

theorem unit384 (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R)) :
    IsUnit (384:R) := by
  apply isUnit_of_dvd_unit _ (hu 8 (by decide))
  exact ⟨105,by norm_num [Nat.factorial]⟩

theorem speed_residue {S : Type*} [CommRing S]
    (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (ρ : R →+* S) (hρ : ρ h = 0) : ρ (speed h) = 1 := by
  have hv := congrArg ρ (Ring.inverse_mul_cancel _ (unit384 hu))
  simpa [speed,hρ] using hv

/-- The square of the new parameter is the fourth logarithm polynomial in h². -/
theorem eta_log (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) :
    24*(eta h)^2 = 24*h^2-12*(h^2)^2+8*(h^2)^3-6*(h^2)^4 := by
  have hv : (384:R)*speed h=384-96*h^2+52*(h^2)^2-35*(h^2)^3 := by
    rw [speed,←mul_assoc,Ring.mul_inverse_cancel _ (unit384 hu),one_mul]
  have hy : (h^2)^5=0 := by rw [←pow_mul]; exact hh
  apply ((unit384 hu).pow 2).mul_left_cancel
  calc
    _ = 24*h^2*((384:R)*speed h)^2 := by unfold eta; ring
    _ = _ := by
      rw [hv]
      linear_combination (226176 - 87360*h^2 + 29400*(h^2)^2)*hy

private theorem exp9_cleared (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (z : R) (hz : z^5=0) :
    24*exp9 R z = 24+24*z+12*z^2+4*z^3+z^4 := by
  have hu₂ : IsUnit (2:R) := by simpa [Nat.factorial] using hu 2 (by decide)
  have hu₆ : IsUnit (6:R) := by simpa [Nat.factorial] using hu 3 (by decide)
  have hu₂₄ : IsUnit (24:R) := by simpa [Nat.factorial] using hu 4 (by decide)
  have hi : exp9 R z = ∑ j ∈ Finset.range 5, Ring.inverse (j.factorial:R)*z^j := by
    unfold exp9
    rw [show 10=5+5 by decide,Finset.sum_range_add]
    simp [pow_add,hz]
  have hl : exp9 R z =
      1+z+Ring.inverse (2:R)*z^2+Ring.inverse (6:R)*z^3+Ring.inverse (24:R)*z^4 := by
    rw [hi]
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [hl]
  linear_combination 12*z^2*(Ring.mul_inverse_cancel _ hu₂) +
    4*z^3*(Ring.mul_inverse_cancel _ hu₆) + z^4*(Ring.mul_inverse_cancel _ hu₂₄)

private theorem exp_log_cleared (x : R) (hx : x^5=0) :
    let y := 24*x-12*x^2+8*x^3-6*x^4
    24^5+24^4*y+12*24^2*y^2+4*24*y^3+y^4 = 24^4*(24*(1+x)) := by
  dsimp only
  linear_combination (-1658880-110592*x-55296*x^2+186624*x^3-227328*x^4+367104*x^5-
    259584*x^6+152704*x^7-74496*x^8+24192*x^9-6912*x^10+1296*x^11)*hx

theorem eta_exp (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) : exp9 R ((eta h)^2) = 1+h^2 := by
  have hu₂₄ : IsUnit (24:R) := by simpa [Nat.factorial] using hu 4 (by decide)
  have hy : (h^2)^5=0 := by rw [←pow_mul]; exact hh
  have hz : ((eta h)^2)^5=0 := by rw [eta,mul_pow,mul_pow,hy,zero_mul]
  apply hu₂₄.mul_left_cancel
  rw [exp9_cleared hu _ hz]
  apply (hu₂₄.pow 4).mul_left_cancel
  calc
    _ = 24^5+24^4*(24*(eta h)^2)+12*24^2*(24*(eta h)^2)^2+
        4*24*(24*(eta h)^2)^3+(24*(eta h)^2)^4 := by ring
    _ = _ := by rw [eta_log hu h hh]; exact exp_log_cleared _ hy

end Heisenberg.ScaledGrid
