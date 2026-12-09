import Heisenberg.CentralTransfer
import Heisenberg.CyclicCertificates
import Heisenberg.Twist
import Mathlib.Tactic.FinCases

namespace Heisenberg.CyclicCertificates

open AbelianValuation TreeProduct Transfer

variable {p : ℕ} [hp' : Fact p.Prime]

private def enumerate (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := i.val
  invFun i := ⟨i.val,i.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv i := ZMod.natCast_zmod_val i

private theorem sum_val {R : Type*} [AddCommMonoid R] (p : ℕ) [NeZero p] (f : ℕ → R) :
    (∑ i : ZMod p, f i.val) = ∑ i ∈ Finset.range p, f i := by
  rw [←(enumerate p).sum_comp,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => congrArg f (ZMod.val_natCast_of_lt i.isLt)

/-- Interpretation of a vector of integer coefficients in the integral order. -/
noncomputable def evaluate (p : ℕ) [NeZero p] (u : Vec) : Order p :=
  ∑ i : ZMod p, (read u i.val : Order p) * (root p)^i.val

private theorem read_tab (f : ℕ → ℤ) (i : ZMod p) : read (tab p f) i.val = f i.val := by
  simp only [read,tab,List.getElem?_toArray,List.getElem?_map,List.getElem?_range i.val_lt]
  rfl

private theorem evaluate_add (u v : Vec) :
    evaluate p (add p u v) = evaluate p u + evaluate p v := by
  simp [evaluate,add,read_tab,add_mul,Finset.sum_add_distrib]

private theorem evaluate_sub (u v : Vec) :
    evaluate p (sub p u v) = evaluate p u - evaluate p v := by
  simp [evaluate,sub,read_tab,sub_mul,Finset.sum_sub_distrib]

private theorem evaluate_scale (a : ℤ) (u : Vec) :
    evaluate p (scale p a u) = (a:Order p)*evaluate p u := by
  simp [evaluate,scale,read_tab,mul_assoc,Finset.mul_sum]

private theorem evaluate_constant (p : ℕ) [Fact p.Prime] (a : ℤ) :
    evaluate p (constant p a) = 0 := by
  simp only [evaluate,constant,read_tab,←Finset.mul_sum]
  rw [sum_val p (fun n => (root p)^n),root_relation,mul_zero]

private theorem evaluate_scalar (a : ℤ) :
    evaluate p (scalar p a) = (a:Order p) := by
  simp [evaluate,scalar,read_tab,ite_mul]

private theorem rotate_index (i : ZMod p) (a : ℤ) :
    (((i.val:ℤ)-a) % (p:ℤ)).toNat = (i-a : ZMod p).val := by
  rw [← ZMod.val_intCast, Int.toNat_natCast, Int.cast_sub, Int.cast_natCast,
    ZMod.natCast_zmod_val]

private theorem evaluate_shift (a : ℤ) (u : Vec) :
    evaluate p (shift p a u) = (root p)^(a:ZMod p).val * evaluate p u := by
  have power (i : ZMod p) : (root p)^(i+a : ZMod p).val =
      (root p)^i.val * (root p)^(a:ZMod p).val := by
    rw [ZMod.val_add,root_power_mod,pow_add]
  unfold evaluate
  rw [←Equiv.sum_comp (Equiv.addRight (a:ZMod p))
    (fun i : ZMod p => (read (shift p a u) i.val : Order p) * (root p)^i.val),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (read (shift p a u) (i+a : ZMod p).val : Order p) * (root p)^(i+a : ZMod p).val = _
  rw [shift,read_tab,rotate_index,add_sub_cancel_right,power]
  ring

private theorem evaluate_diff (u : Vec) (d : ℕ) :
    evaluate p (difference p u d) = (root p-1)^d * evaluate p u := by
  induction d with
  | zero => simp [difference]
  | succ d ih =>
    rw [difference,evaluate_sub,evaluate_shift,ih,Int.cast_one,ZMod.val_one'' hp'.out.ne_one,
      pow_one,pow_succ]
    ring

private theorem total_eq (u : Vec) (n : ℕ) :
    total u n = ∑ i ∈ Finset.range n, read u i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Finset.sum_range_succ]

theorem evaluate_residue (u : Vec) :
    residue p (evaluate p u) = (total u p : ZMod p) := by
  simp only [evaluate,map_sum,map_mul,map_intCast,map_pow,residue_root,one_pow,mul_one,
    total_eq,Int.cast_sum]
  exact sum_val p (fun i => (read u i:ZMod p))

/-- Each computed column is exactly the corresponding column of the
unnormalized product. The array shift is justified by reindexing the group sum. -/
theorem evaluate_column (t : ZMod p) (j : Fin 2) (n : ℕ) :
    evaluate p (column p t.val j.val n).1 = product (centralStep (root p) t) n 0 j ∧
    evaluate p (column p t.val j.val n).2 = product (centralStep (root p) t) n 1 j := by
  induction n with
  | zero =>
    fin_cases j <;> simp [column,product,evaluate_scalar,Matrix.one_apply]
  | succ n ih =>
    rw [column,product]
    simp only [advance,evaluate_sub,evaluate_add,evaluate_scale,evaluate_shift,
      Int.cast_natCast,Int.cast_sub,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_ofNat,
      ZMod.natCast_zmod_val,ih.1,ih.2,Matrix.mul_apply,Fin.sum_univ_two,centralStep]
    simp
    <;> constructor <;> ring

/-- The integer recurrence computes the determinant of the graph block in
the cyclotomic order. No numerical comparison of complex eigenvalues is used. -/
theorem evaluate_det (hp : 5 ≤ p) (t : ZMod p) :
    evaluate p (det p t.val) = (centralMatrix (root p) t 1).det := by
  rw [det,evaluate_sub,evaluate_add,evaluate_scalar,central_det hp,
    Matrix.trace_fin_two]
  have h₀ := (evaluate_column t 0 p).1
  have h₁ := (evaluate_column t 1 p).2
  simpa only [Fin.val_zero,Fin.val_one,Int.cast_ofNat] using
    congrArg₂ (fun x y => x+y-4) h₀ h₁

/-- Verification theorem for an exact finite coefficient certificate. -/
theorem checked_order (hp : 5 ≤ p) (t : ZMod p) {d : ℕ} {q : Vec} {k : ℤ}
    (h : Checked p t.val d q k) :
    ExactPower (root p-1) (centralMatrix (root p) t 1).det d := by
  rw [←evaluate_det hp t]
  refine (order_iff_unit_residue _ _).mpr ⟨evaluate p q,?_,?_⟩
  · rw [h.1,evaluate_add,evaluate_diff,evaluate_constant,add_zero]
  · rw [evaluate_residue]
    exact fun hz => h.2 (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))

/-- Twist reflection transports the tree count using the integer graph equivalence. -/
theorem reflected_tree_count (hp : 5 ≤ p) (t : ZMod p) :
    Nat.card (Kirchhoff.UndirectedTrees (1-t)) = Nat.card (Kirchhoff.UndirectedTrees t) := by
  rw [Kirchhoff.undirected_matrix_tree hp,Kirchhoff.undirected_matrix_tree hp]
  exact Nat.card_congr (criticalTwistEquiv p t).symm.toEquiv

private theorem by_certificate (hp : 5 ≤ p) (t : ZMod p) {q : Vec} {k : ℤ}
    (h : Checked p t.val (p-1+depth t) q k) :
    (Nat.card (Kirchhoff.UndirectedTrees t)).factorization p = m₁ t + 2*m₂ t + 3*m₃ p :=
  (tree_valuation_iff hp t).mpr (checked_order hp t h)

private theorem by_reflection (hp : 5 ≤ p) (t u : ZMod p) (hu : 1-t=u)
    (h : (Nat.card (Kirchhoff.UndirectedTrees t)).factorization p = m₁ t + 2*m₂ t + 3*m₃ p) :
    (Nat.card (Kirchhoff.UndirectedTrees u)).factorization p =
      m₁ u + 2*m₂ u + 3*m₃ p := by
  rw [←hu,reflected_tree_count hp t,h]
  simp only [m₁,m₂,exceptional_reflect]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem tree_five (t : ZMod 5) :
    (Nat.card (Kirchhoff.UndirectedTrees t)).factorization 5 = m₁ t + 2*m₂ t + 3*m₃ 5 := by
  have h₀ := by_certificate (by decide) (0:ZMod 5) check_5_0
  have h₂ := by_certificate (by decide) (2:ZMod 5) check_5_2
  have h₃ := by_certificate (by decide) (3:ZMod 5) check_5_3
  rcases (by decide : ∀ u : ZMod 5, u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4) t with rfl|rfl|rfl|rfl|rfl
  · exact h₀
  · exact by_reflection (by decide) (0:ZMod 5) 1 (by decide) h₀
  · exact h₂
  · exact h₃
  · exact by_reflection (by decide) (2:ZMod 5) 4 (by decide) h₂

theorem tree_seven (t : ZMod 7) :
    (Nat.card (Kirchhoff.UndirectedTrees t)).factorization 7 = m₁ t + 2*m₂ t + 3*m₃ 7 := by
  have h₀ := by_certificate (by decide) (0:ZMod 7) check_7_0
  have h₂ := by_certificate (by decide) (2:ZMod 7) check_7_2
  have h₃ := by_certificate (by decide) (3:ZMod 7) check_7_3
  have h₄ := by_certificate (by decide) (4:ZMod 7) check_7_4
  rcases (by decide : ∀ u : ZMod 7, u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6) t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₀
  · exact by_reflection (by decide) (0:ZMod 7) 1 (by decide) h₀
  · exact h₂
  · exact h₃
  · exact h₄
  · exact by_reflection (by decide) (3:ZMod 7) 5 (by decide) h₃
  · exact by_reflection (by decide) (2:ZMod 7) 6 (by decide) h₂

theorem tree_nineteen_exceptional (t : ZMod 19) (ht : Exceptional t) :
    (Nat.card (Kirchhoff.UndirectedTrees t)).factorization 19 = 501 := by
  have h₄ := by_certificate (by decide) (4:ZMod 19) check_19_4
  rcases (exceptional_19 t).mp ht with rfl|rfl
  · exact h₄
  · exact by_reflection (by decide) (4:ZMod 19) 16 (by decide) h₄

end Heisenberg.CyclicCertificates
