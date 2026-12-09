import Heisenberg.LargePrimes
import Heisenberg.Seven
import Heisenberg.Nineteen

namespace Heisenberg

theorem prime_cases {p : ℕ} [hp' : Fact p.Prime] (hp : 5 ≤ p) :
    p=5 ∨ p=7 ∨ 11≤p := by
  by_cases hl : 11 ≤ p
  · exact Or.inr (Or.inr hl)
  have h := hp'.out
  interval_cases p <;> first | omega | contradiction

/-- The actual p-primary subgroup has exponent exactly p³ for every
admissible prime and every twist, independently of the middle rank. -/
theorem primary_exponent {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) :
    AddMonoid.exponent (Primary p t) = p^3 := by
  rcases prime_cases hp with rfl|rfl|hl
  · exact Five.all_exponents t
  · exact Seven.all_exponents t
  · by_cases he : p=19
    · subst p
      by_cases ht : Exceptional t
      · exact Nineteen.exceptional_exponent t ht
      · exact exponent_large hl t (by simp [depth,ht])
    · exact exponent_large hl t (by unfold depth; split_ifs <;> omega)

theorem primary_annihilated {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) :
    ∀ x : Primary p t, p^3 • x = 0 :=
  AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp (dvd_of_eq (primary_exponent hp t))

end Heisenberg
