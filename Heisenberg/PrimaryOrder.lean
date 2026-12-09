import Heisenberg.Primary
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorization.Basic

namespace Heisenberg

/-- The explicitly defined primary subgroup realizes the full p-part of the order. -/
theorem primary_card (p : ℕ) [hp : Fact p.Prime] (G : Type*) [AddCommGroup G] [Finite G] :
    Nat.card (pPrimary p G) = p^(Nat.card G).factorization p := by
  classical
  let P := pPrimary p G
  have hindex : ¬ p ∣ P.index := by
    intro hd
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' (G := G ⧸ P) p hd
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective P x
    have hk : (QuotientAddGroup.mk' P) (p • a) = 0 := by
      rw [map_nsmul, ← hx, addOrderOf_nsmul_eq_zero]
    obtain ⟨k,hk⟩ := (QuotientAddGroup.eq_zero_iff _).mp hk
    have ha : a ∈ P := ⟨k+1, by rw [pow_succ, mul_smul]; exact hk⟩
    have haz : (QuotientAddGroup.mk' P) a = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ha
    rw [haz,addOrderOf_zero] at hx
    exact hp.out.ne_one hx.symm
  let n := Nat.card P
  let m := n / p^(n.factorization p)
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out hn
  have hprod : p^(n.factorization p)*m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm1 : m = 1 := by
    by_contra hh
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hh
    have hdn : q ∣ n := hprod ▸ dvd_mul_of_dvd_right hd _
    letI : Fact q.Prime := ⟨hq⟩
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' (G := P) q hdn
    obtain ⟨k,hxk⟩ := x.property
    have hk : (p^k) • x = 0 := Subtype.ext hxk
    have hdiv := addOrderOf_dvd_of_nsmul_eq_zero hk
    rw [hx] at hdiv
    exact hm ((Nat.prime_eq_prime_of_dvd_pow hq hp.out hdiv) ▸ hd)
  have hf : (Nat.card G).factorization p = n.factorization p := by
    rw [← P.card_mul_index, Nat.factorization_mul hn (by exact Nat.card_pos.ne' : P.index ≠ 0),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hindex, add_zero]
  rw [hf]
  simpa [hm1] using hprod.symm

end Heisenberg
