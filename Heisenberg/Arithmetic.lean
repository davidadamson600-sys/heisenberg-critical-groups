import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Heisenberg

def Exceptional {p : ℕ} (t : ZMod p) : Prop := 2*(2*t-1)^2 = 3

instance {p : ℕ} (t : ZMod p) : Decidable (Exceptional t) :=
  inferInstanceAs (Decidable (_ = _))

def topMultiplicity (p : ℕ) : ℕ := if p % 3 = 2 then 2 else 10

def depth {p : ℕ} (t : ZMod p) : ℕ :=
  if Exceptional t then (if p = 19 then 6 else 4) else 2

def m₁ {p : ℕ} (t : ZMod p) : ℕ :=
  if Exceptional t then
    if p = 19 then 369 else p^2+p-17
  else p^2-p-1

def m₂ {p : ℕ} (t : ZMod p) : ℕ :=
  if Exceptional t then
    if p = 19 then 51 else 2*p+7-topMultiplicity p
  else 2*p-1-topMultiplicity p

def m₃ (p : ℕ) : ℕ := topMultiplicity p

theorem m₃_pos (p : ℕ) : 0 < m₃ p := by
  unfold m₃ topMultiplicity
  split <;> decide

private theorem small_cast_ne {p k : ℕ} (hk : 0 < k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := fun h =>
  (Nat.not_dvd_of_pos_of_lt hk hkp) ((ZMod.natCast_zmod_eq_zero_iff_dvd k p).mp h)

theorem two_ne {p : ℕ} (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 :=
  small_cast_ne (k := 2) (by decide) (by omega)

theorem three_ne {p : ℕ} (hp : 5 ≤ p) : (3 : ZMod p) ≠ 0 :=
  small_cast_ne (k := 3) (by decide) (by omega)

theorem exceptional_reflect {p : ℕ} (t : ZMod p) : Exceptional (1-t) ↔ Exceptional t := by
  unfold Exceptional
  rw [show 2*(1-t)-1 = -(2*t-1) by ring, neg_sq]

theorem exceptional_iff_square {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (∃ t : ZMod p, Exceptional t) ↔ IsSquare (6 : ZMod p) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨2*(2*t-1), ?_⟩
    unfold Exceptional at ht
    linear_combination -2 * ht
  · rintro ⟨r, hr⟩
    refine ⟨(r+2)/4, ?_⟩
    have h4 : (4 : ZMod p) ≠ 0 := small_cast_ne (k := 4) (by decide) (by omega)
    have h2 := two_ne (p := p) hp
    have he : 2*((r+2)/4)-1 = r/2 := by field_simp [h4,h2] <;> ring
    unfold Exceptional
    rw [he]
    calc
      2*(r/2)^2 = (r*r)/2 := by field_simp [h2] <;> ring
      _ = 3 := by rw [← hr]; field_simp [h2] <;> ring

theorem exceptional_pair {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {t : ZMod p}
    (ht : Exceptional t) (u : ZMod p) :
    Exceptional u ↔ u = t ∨ u = 1-t := by
  constructor
  · intro hu
    unfold Exceptional at hu ht
    have h : (8 : ZMod p)*((u-t)*(u+t-1)) = 0 := by linear_combination hu - ht
    have h8 : (8 : ZMod p) ≠ 0 := by
      rw [show (8 : ZMod p) = 2^3 by ring]
      exact pow_ne_zero _ (two_ne hp)
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h8) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · right
      linear_combination h
  · rintro (rfl | rfl)
    · exact ht
    · exact (exceptional_reflect t).mpr ht

theorem exceptional_pair_distinct {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {t : ZMod p}
    (ht : Exceptional t) : t ≠ 1-t := by
  intro h
  have hh : 2*t-1 = 0 := by linear_combination h
  have h3 : (3 : ZMod p) = 0 := by simpa [Exceptional, hh] using ht.symm
  exact three_ne hp h3

/-- After clearing the denominators, this is the numerator obtained from (6)
using v = (1-2t)/6. The clearing factor is 41472 = 3·13824. -/
def nextNumerator {p : ℕ} (t : ZMod p) : ZMod p :=
  8*(2*t-1)^4 + 8*(2*t-1)^2 + 27

theorem numerator_on_exceptional {p : ℕ} {t : ZMod p} (ht : Exceptional t) :
    nextNumerator t = 57 := by
  unfold Exceptional at ht
  unfold nextNumerator
  linear_combination (4*(2*t-1)^2+10) * ht

theorem next_vanishes_iff_19 {p : ℕ} (hp : 5 ≤ p) [Fact p.Prime] {t : ZMod p}
    (ht : Exceptional t) : nextNumerator t = 0 ↔ p = 19 := by
  rw [numerator_on_exceptional ht, show (57 : ZMod p) = 3*19 by ring,
    mul_eq_zero, or_iff_right (three_ne hp)]
  change ((19 : ℕ) : ZMod p) = 0 ↔ p = 19
  rw [ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.dvd_prime (by decide : Nat.Prime 19)]
  omega

theorem exceptional_19 : ∀ t : ZMod 19, Exceptional t ↔ t = 4 ∨ t = 16 := by decide

theorem multiplicities_19 (t : ZMod 19) (ht : t = 4 ∨ t = 16) :
    (m₁ t, m₂ t, m₃ 19, depth t) = (369, 51, 10, 6) := by
  rcases ht with rfl | rfl <;> decide

theorem weighted_count {p : ℕ} (hp : 5 ≤ p) (t : ZMod p) :
    m₁ t + 2*m₂ t + 3*m₃ p + 3 = p^2 + (depth t + 1)*p + topMultiplicity p := by
  have hp2 : 25 ≤ p^2 := by nlinarith
  by_cases ht : Exceptional t
  · by_cases h19 : p = 19
    · subst p
      simp [m₁, m₂, m₃, depth, ht, topMultiplicity]
    · simp only [m₁, m₂, m₃, depth, if_pos ht, if_neg h19]
      unfold topMultiplicity
      split <;> omega
  · simp only [m₁, m₂, m₃, depth, if_neg ht]
    have hp_le : p+1 ≤ p^2 := by nlinarith
    unfold topMultiplicity
    split <;> omega

end Heisenberg
