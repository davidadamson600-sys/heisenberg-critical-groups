import Heisenberg.Arithmetic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace Heisenberg

private theorem residue_sign (p : ℕ) (h₂ : p%2=1) (h₃ : p%3≠0) :
    ((if p%8=1 ∨ p%8=7 then 1 else -1 : ℤ) *
     ((if p%4=1 then 1 else -1 : ℤ) * (if p%3=1 then 1 else -1 : ℤ)) = 1) ↔
    p%24=1 ∨ p%24=5 ∨ p%24=19 ∨ p%24=23 := by
  have table : ∀ r : Fin 24, r.val%2=1 → r.val%3≠0 →
      (((if r.val%8=1 ∨ r.val%8=7 then 1 else -1 : ℤ) *
        ((if r.val%4=1 then 1 else -1 : ℤ) * (if r.val%3=1 then 1 else -1 : ℤ)) = 1) ↔
      r.val=1 ∨ r.val=5 ∨ r.val=19 ∨ r.val=23) := by decide
  have reduce (d : ℕ) (hd : d ∣ 24) : (p%24)%d = p%d := Nat.mod_mod_of_dvd p hd
  have tab := table ⟨p%24,Nat.mod_lt _ (by decide)⟩
  dsimp only at tab
  rw [reduce 2 (by decide), reduce 3 (by decide), reduce 4 (by decide), reduce 8 (by decide)] at tab
  exact tab h₂ h₃

theorem exceptional_residues {p : ℕ} [hp' : Fact p.Prime] (hp : 5 ≤ p) :
    (∃ t : ZMod p, Exceptional t) ↔
      p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 19 ∨ p % 24 = 23 := by
  have h2 : p ≠ 2 := by omega
  have ho := Nat.Prime.mod_two_eq_one_iff_ne_two.mpr h2
  have h3 : p % 3 ≠ 0 := by
    intro hz
    have hd := (Nat.dvd_prime hp'.out).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2*3 by ring]
    exact mul_ne_zero (two_ne hp) (three_ne hp)
  have q3 : legendreSym 3 (p:ℤ) = if p % 3 = 1 then 1 else -1 := by
    rw [legendreSym.mod 3 (p:ℤ), ← Int.natCast_mod]
    by_cases hh : p % 3 = 1
    · simp [hh]
    · have hr : p % 3 = 2 := by omega
      rw [if_neg hh, hr]
      change legendreSym 3 2 = -1
      rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      decide
  have sign : (-1 : ℤ)^(p/2) = if p % 4 = 1 then 1 else -1 := by
    by_cases hh : p % 4 = 1
    · simp [hh, ZMod.neg_one_pow_div_two_of_one_mod_four hh]
    · have h : p % 4 = 3 := by omega
      simp [hh, ZMod.neg_one_pow_div_two_of_three_mod_four h]
  have rec : legendreSym p 3 = (-1:ℤ)^(p/2) * legendreSym 3 (p:ℤ) := by
    simpa using legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by decide) h2
  apply (exceptional_iff_square hp).trans
  apply (legendreSym.eq_one_iff' p (a := 6) h6).symm.trans
  change legendreSym p (2*3 : ℤ) = 1 ↔ _
  rw [legendreSym.mul, legendreSym.at_two h2, ZMod.χ₈_nat_eq_if_mod_eight, rec, sign, q3]
  simp only [ho, Nat.one_ne_zero, if_false]
  exact residue_sign p ho h3

theorem exceptional_count {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (Finset.univ.filter (fun t : ZMod p => Exceptional t)).card =
      if p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 19 ∨ p % 24 = 23 then 2 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨t,ht⟩ := (exceptional_residues hp).mpr h
    have hf : Finset.univ.filter (fun u : ZMod p => Exceptional u) = {t,1-t} := by
      ext u
      simp [exceptional_pair hp ht u]
    rw [hf, Finset.card_pair (exceptional_pair_distinct hp ht)]
  · have hf : Finset.univ.filter (fun u : ZMod p => Exceptional u) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro u _ hu
      exact h ((exceptional_residues hp).mp ⟨u,hu⟩)
    simp [hf]

end Heisenberg
