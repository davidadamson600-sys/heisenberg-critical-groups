import Heisenberg.Arithmetic
import Mathlib.Tactic.IntervalCases

namespace Heisenberg

def firstDegree (p : ℕ) := topMultiplicity p / 2 + 1

def liftDegree {p : ℕ} (t : ZMod p) := max (firstDegree p) (2*depth t - 1)

private theorem small_primes {p : ℕ} (h : p.Prime) (h₀ : 5 ≤ p) (h₁ : p < 13) :
    p=5 ∨ p=7 ∨ p=11 := by
  interval_cases p <;> first | decide | (exfalso; revert h; decide)

private theorem exceptional_ge {p : ℕ} [h : Fact p.Prime] (hp : 5 ≤ p) {t : ZMod p}
    (ht : Exceptional t) (h5 : p ≠ 5) : 13 ≤ p := by
  by_contra! hh
  rcases small_primes h.out hp hh with rfl|rfl|rfl
  · exact h5 rfl
  · exact (by decide : ∀ u : ZMod 7, ¬ Exceptional u) t ht
  · exact (by decide : ∀ u : ZMod 11, ¬ Exceptional u) t ht

/-- The unique lost range in the coisotropy inequality used in Section 7. -/
theorem coisotropic_range {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) :
    p + firstDegree p < 2*liftDegree t ↔ p=5 ∧ Exceptional t := by
  by_cases ht : Exceptional t
  · by_cases h5 : p=5
    · subst p; simp [ht, firstDegree, topMultiplicity, liftDegree, depth]
    · have hlarge := exceptional_ge hp ht h5
      by_cases h19 : p=19
      · subst p; simp [ht, firstDegree, topMultiplicity, liftDegree, depth]
      · simp only [ht, h5, h19, depth, firstDegree, topMultiplicity, liftDegree,
          if_true, if_false, false_and, iff_false, not_lt]
        split <;> omega
  · simp only [ht, depth, liftDegree, firstDegree, topMultiplicity, if_false, and_false,
        iff_false, not_lt]
    split <;> omega

theorem ladder_in_range {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) :
    depth t - 2 ≤ (p-1)/2 := by
  by_cases he : Exceptional t <;> by_cases h19 : p=19
  all_goals simp [depth, he, h19] <;> omega

end Heisenberg
