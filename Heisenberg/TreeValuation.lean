import Heisenberg.TreeFactors
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace Heisenberg.TreeProduct

open AbelianValuation Polynomial

variable {p : ℕ} [hp' : Fact p.Prime]

/-- The order used for the coefficient calculation embeds in its fraction
field. We identify the defining geometric sum with the prime cyclotomic
polynomial to verify this for the actual quotient. -/
theorem order_domain (p : ℕ) [hp : Fact p.Prime] : IsDomain (Order p) := by
  have hirr : Irreducible (geom p) := by
    rw [show geom p = cyclotomic p ℤ from (cyclotomic_prime ℤ p).symm]
    exact cyclotomic.irreducible hp.out.pos
  haveI hI : (geomIdeal p).IsPrime := (Ideal.span_singleton_prime hirr.ne_zero).mpr hirr.prime
  exact Ideal.Quotient.isDomain _

theorem order_charZero (p : ℕ) [Fact p.Prime] : CharZero (Order p) := by
  letI := order_domain p
  apply (CharZero.charZero_iff_forall_prime_ne_zero (Order p)).mpr
  intro q hq h
  have hnd := (integer_order p q hq.ne_zero).2
  rw [h] at hnd
  exact hnd (dvd_zero _)

/-- The two Fourier products equal the scaled undirected tree count *in*
the integral cyclotomic order. The field computation is transported across
an explicit injective homomorphism. -/
theorem order_tree_product (hp : 5 ≤ p) (t : ZMod p) :
    (p:Order p)^3 * (Nat.card (Kirchhoff.UndirectedTrees t):Order p) =
      (∏ q : {q : ZMod p × ZMod p // q ≠ (0,0)},
        -eigenvalue (root p) q.val.1 q.val.2) *
      (∏ s : {s : ZMod p // s≠0}, (centralMatrix (root p) t s.val).det ^ p) := by
  letI := order_domain p
  letI := order_charZero p
  exact integral_tree_product (algebraMap (Order p) (FractionRing (Order p)))
    (IsFractionRing.injective _ _) hp _ (root_power p) (root_ne_one p) t

private theorem scaled_tree_order (hp : 5 ≤ p) (t : ZMod p) :
    ExactPower (root p-1)
      ((p:Order p)^3 * (Nat.card (Kirchhoff.UndirectedTrees t):Order p))
      ((p-1)*(3 + (Nat.card (Kirchhoff.UndirectedTrees t)).factorization p)) := by
  have hn : Nat.card (Kirchhoff.UndirectedTrees t) ≠ 0 := by
    letI := critical_finite hp t
    rw [Kirchhoff.undirected_matrix_tree hp t]
    exact Nat.card_pos.ne'
  rw [mul_add]
  exact exact_order_mul (exact_order_pow (prime_order p) 3) (integer_order p _ hn)

private theorem exact_or_dvd {D : Type*} [CommRing D] (π x : D) (n : ℕ) :
    (∃ d : ℕ, ExactPower π x d) ∨ π^n ∣ x := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    rcases ih with h|h
    · exact Or.inl h
    · by_cases hs : π^(n+1) ∣ x
      · exact Or.inr hs
      · exact Or.inl ⟨n,h,hs⟩

private theorem exact_order_of_factor {D : Type*} [CommRing D] {π x a : D} {n m : ℕ}
    {ι : Type*} [Fintype ι] (f : ι → D) (i : ι) (hi : f i = x) (hm : m ≠ 0)
    (h : ExactPower π (a * ∏ j, (f j)^m) n) : ∃ d, ExactPower π x d := by
  refine (exact_or_dvd π x (n+1)).resolve_right ?_
  intro hd
  apply h.2
  refine hd.trans (dvd_mul_of_dvd_right ?_ _)
  rw [←hi]
  exact (dvd_pow_self (f i) hm).trans
    (Finset.dvd_prod_of_mem (fun j => (f j)^m) (Finset.mem_univ i))

/-- Finiteness of the central order follows from the tree identity itself. -/
theorem central_order_exists (hp : 5 ≤ p) (t : ZMod p) :
    ∃ d : ℕ, ExactPower (root p-1) (centralMatrix (root p) t 1).det d := by
  have h := scaled_tree_order hp t
  rw [order_tree_product hp t] at h
  exact exact_order_of_factor
    (fun s : {s : ZMod p // s≠0} => (centralMatrix (root p) t s.val).det)
    ⟨1,one_ne_zero⟩ rfl hp'.out.ne_zero h

/-- The actual tree valuation is determined by the order of one p by p
central matrix. All abelian and conjugate multiplicities have been evaluated. -/
theorem tree_valuation_of_central_order (hp : 5 ≤ p) (t : ZMod p) {d : ℕ}
    (hd : ExactPower (root p-1) (centralMatrix (root p) t 1).det d) :
    (Nat.card (Kirchhoff.UndirectedTrees t)).factorization p + 3 =
      2*p + topMultiplicity p + d*p := by
  have h := scaled_tree_order hp t
  rw [order_tree_product hp t] at h
  have he := exact_order_unique h
    (exact_order_mul (abelian_product_order hp) (central_product_order t hd))
  rw [←mul_add] at he
  rw [Nat.add_comm _ 3]
  exact Nat.mul_left_cancel (Nat.sub_pos_of_lt hp'.out.one_lt) he

/-- An equivalence between the predicted weighted count for the original
graph and a single exact cyclotomic divisibility statement. Neither direction
uses the multiplicities of the critical group as inputs. -/
theorem tree_valuation_iff (hp : 5 ≤ p) (t : ZMod p) :
    (Nat.card (Kirchhoff.UndirectedTrees t)).factorization p = m₁ t + 2*m₂ t + 3*m₃ p ↔
      ExactPower (root p-1) (centralMatrix (root p) t 1).det (p-1+depth t) := by
  have hw : m₁ t + 2*m₂ t + 3*m₃ p + 3 =
      2*p + topMultiplicity p + (p-1+depth t)*p := by
    rw [weighted_count hp]
    have hp₂ : (p-1)*p+p=p^2 := by
      rw [←Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1≤p by omega),pow_two]
    rw [add_mul,add_mul,one_mul]
    nlinarith only [hp₂]
  constructor
  · intro ht
    obtain ⟨d,hd⟩ := central_order_exists hp t
    have he := tree_valuation_of_central_order hp t hd
    rw [ht,hw] at he
    have heq := Nat.mul_right_cancel hp'.out.pos (Nat.add_left_cancel he)
    rw [heq]
    exact hd
  · intro hd
    exact Nat.add_right_cancel ((tree_valuation_of_central_order hp t hd).trans hw.symm)

end Heisenberg.TreeProduct
