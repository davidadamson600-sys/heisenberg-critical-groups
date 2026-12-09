import Heisenberg.TruncatedBCH
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Module
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Module.NatInt

namespace Heisenberg.TruncatedCosh

open Finset Heisenberg.TruncatedBCH

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

noncomputable def paired (A : S) (h v : R) : S :=
  let Y := h • A + (h^2*v) • (1:S)
  exp9 R Y + exp9 R (-Y) - 2

private theorem even_expansion (hu : ∀ i : ℕ, i≤9 → IsUnit (i.factorial:R)) (X : S) :
    (20160:R) • (exp9 R X + exp9 R (-X) - 2) =
      (20160:R) • X^2 + (1680:R) • X^4 + (56:R) • X^6 + X^8 := by
  have hp (n : ℕ) (hn : n ∈ range 10) :
      (20160:R) • (Ring.inverse (n.factorial:R) • X^n +
        Ring.inverse (n.factorial:R) • (-X)^n) =
      if n%2=0 then ((40320/n.factorial:ℕ):R) • X^n else 0 := by
    have h := mem_range.mp hn
    by_cases he : n%2=0
    · have hn8 : n ≤ 8 := by omega
      have hd : n.factorial ∣ 40320 := Nat.factorial_dvd_factorial hn8
      have hmul : ((40320/n.factorial:ℕ):R) * (n.factorial:R) = 40320 := by
        rw [←Nat.cast_mul,Nat.div_mul_cancel hd]; norm_num
      rw [if_pos he,(Nat.even_iff.mpr he).neg_pow,←add_smul,smul_smul]
      congr 1
      apply (hu n (by omega)).mul_left_cancel
      calc
        _ = (40320:R) * ((n.factorial:R)*Ring.inverse (n.factorial:R)) := by ring
        _ = _ := by rw [Ring.mul_inverse_cancel _ (hu n (by omega)),mul_one,
          mul_comm (n.factorial:R),hmul]
    · have ho : Odd n := Nat.odd_iff.mpr (by omega)
      rw [if_neg he,ho.neg_pow,smul_neg,add_neg_cancel,smul_zero]
  rw [exp9,exp9,←sum_add_distrib,smul_sub,Finset.smul_sum,sum_congr rfl hp]
  norm_num [sum_range_succ,Nat.factorial]
  rw [show (2:S)=1+1 by norm_num]
  module

private theorem shifted_pow (h v : R) (A : S) (n : ℕ) :
    (h • A + (h^2*v) • (1:S))^n =
      ∑ j ∈ range (n+1), ((n.choose j:R) * h^(n+j) * v^j) • A^(n-j) := by
  have hc : Commute ((h^2*v) • (1:S)) (h • A) := by
    show ((h^2*v) • (1:S))*(h • A) = (h • A)*((h^2*v) • (1:S))
    rw [smul_mul_assoc,one_mul,mul_smul_comm,mul_one]
  rw [add_comm,hc.add_pow]
  apply sum_congr rfl
  intro j hj
  have hle := mem_range.mp hj
  rw [←Nat.cast_comm,←nsmul_eq_mul,←Nat.cast_smul_eq_nsmul R,smul_pow,smul_pow,
    one_pow,smul_mul_assoc,one_mul,smul_smul,smul_smul]
  congr 1
  rw [mul_pow,←pow_mul,show n+j=2*j+(n-j) by omega,pow_add]
  ring

set_option maxHeartbeats 2000000 in
private theorem single_direction (hu : ∀ i : ℕ, i≤9 → IsUnit (i.factorial:R))
    (h v : R) (hh : h^9=0) (A : S) :
    (20160:R) • paired A h v =
      h^2 • ((20160:R) • A^2) + h^3 • ((40320*v) • A) +
      h^4 • ((20160*v^2) • (1:S) + (1680:R) • A^4) +
      h^5 • ((6720*v) • A^3) +
      h^6 • ((10080*v^2) • A^2 + (56:R) • A^6) +
      h^7 • ((6720*v^3) • A + (336*v) • A^5) +
      h^8 • ((1680*v^4) • (1:S) + (840*v^2) • A^4 + A^8) := by
  have hz (n : ℕ) (hn : 9≤n) : h^n=0 := pow_eq_zero_of_le hn hh
  unfold paired
  rw [even_expansion hu,shifted_pow,shifted_pow,shifted_pow,shifted_pow]
  norm_num [sum_range_succ,Nat.choose,hh,hz 10 (by decide),hz 11 (by decide),
    hz 12 (by decide),hz 13 (by decide),hz 14 (by decide),hz 15 (by decide),hz 16 (by decide)]
  module

def triple (A B C : S) (n : ℕ) := A^n+B^n+C^n

/-- Common-denominator coefficients valid already over the coefficient ring. -/
def scaledJet (A B C : S) (v : R) : ℕ → S
  | 0 => (20160:R) • triple A B C 2
  | 1 => (40320*v) • triple A B C 1
  | 2 => (60480*v^2) • (1:S) + (1680:R) • triple A B C 4
  | 3 => (6720*v) • triple A B C 3
  | 4 => (10080*v^2) • triple A B C 2 + (56:R) • triple A B C 6
  | 5 => (6720*v^3) • triple A B C 1 + (336*v) • triple A B C 5
  | 6 => (5040*v^4) • (1:S) + (840*v^2) • triple A B C 4 + triple A B C 8
  | _ => 0

set_option maxHeartbeats 1500000 in
/-- The normalized operator coefficients through degree six come from the
three actual symmetric exponentials before dividing out h². -/
theorem three_directions (hu : ∀ i : ℕ, i≤9 → IsUnit (i.factorial:R))
    (h v : R) (hh : h^9=0) (A B C : S) :
    (20160:R) • (paired A h v + paired B h v + paired C h v) =
      ∑ j ∈ range 7, h^(j+2) • scaledJet A B C v j := by
  rw [smul_add,smul_add,single_direction hu h v hh A,
    single_direction hu h v hh B,single_direction hu h v hh C]
  norm_num [sum_range_succ,scaledJet,triple]
  module

end Heisenberg.TruncatedCosh
