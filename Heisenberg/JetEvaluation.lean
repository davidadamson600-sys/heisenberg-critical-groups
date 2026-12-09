import Heisenberg.TruncatedCosh
import Heisenberg.CyclicGrid
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.IntervalCases

namespace Heisenberg.JetEvaluation

open Finset Matrix Heisenberg.TruncatedCosh Heisenberg.ScaledGrid

variable {k R ι : Type*} [Field k] [CommRing R] [Fintype ι]

/-- Coordinatewise extension along a homomorphism of coefficient rings. -/
def liftVec (φ : k →+* R) (x : ι → k) : ι → R := fun i => φ (x i)

/-- A matrix acts by the prescribed linear map on all extended vectors. -/
def Carries (φ : k →+* R) (A : Matrix ι ι R) (B : Module.End k (ι → k)) : Prop :=
  ∀ x, A *ᵥ liftVec φ x = liftVec φ (B x)

namespace Carries

variable {φ : k →+* R} {A C : Matrix ι ι R} {B D : Module.End k (ι → k)}

theorem add (ha : Carries φ A B) (hc : Carries φ C D) : Carries φ (A+C) (B+D) := by
  intro x
  rw [add_mulVec,ha,hc]
  funext i
  simp [liftVec]

theorem neg (ha : Carries φ A B) : Carries φ (-A) (-B) := by
  intro x
  rw [neg_mulVec,ha]
  funext i
  simp [liftVec]

theorem smul (ha : Carries φ A B) (a : k) : Carries φ (φ a • A) (a • B) := by
  intro x
  rw [smul_mulVec_assoc,ha]
  funext i
  simp [liftVec]

theorem smul_eq (ha : Carries φ A B) {a : k} {b : R} (h : φ a=b) :
    Carries φ (b • A) (a • B) := h ▸ ha.smul a

variable [DecidableEq ι]

theorem one (φ : k →+* R) : Carries (ι:=ι) φ 1 1 := by
  intro x
  rw [one_mulVec,Module.End.one_apply]

theorem pow (ha : Carries φ A B) (n : ℕ) : Carries φ (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one _
  | succ n ih =>
    intro x
    rw [pow_succ,pow_succ,←mulVec_mulVec,ha,ih,Module.End.mul_apply]

theorem triple_ext {A' : Matrix ι ι R} {B' : Module.End k (ι → k)}
    (ha : Carries φ A B) (hc : Carries φ C D) (ht : Carries φ A' B') (n : ℕ) :
    Carries φ (triple A C A' n) (triple B D B' n) :=
  ((ha.pow n).add (hc.pow n)).add (ht.pow n)

set_option maxHeartbeats 600000 in
theorem scaled {A' : Matrix ι ι R} {B' : Module.End k (ι → k)}
    (ha : Carries φ A B) (hc : Carries φ C D) (ht : Carries φ A' B')
    (v : k) (n : ℕ) (hn : n≤6) :
    Carries φ (scaledJet A C A' (φ v) n) (scaledJet B D B' v n) := by
  have tr := ha.triple_ext hc ht
  have id := one (ι:=ι) φ
  interval_cases n <;> rw [scaledJet,scaledJet]
  · exact (tr 2).smul_eq (by rw [map_ofNat])
  · exact (tr 1).smul_eq (by rw [_root_.map_mul,map_ofNat])
  · exact (id.smul_eq (by rw [_root_.map_mul,map_ofNat,_root_.map_pow])).add
      ((tr 4).smul_eq (by rw [map_ofNat]))
  · exact (tr 3).smul_eq (by rw [_root_.map_mul,map_ofNat])
  · exact ((tr 2).smul_eq (by rw [_root_.map_mul,map_ofNat,_root_.map_pow])).add
      ((tr 6).smul_eq (by rw [map_ofNat]))
  · exact ((tr 1).smul_eq (by rw [_root_.map_mul,map_ofNat,_root_.map_pow])).add
      ((tr 5).smul_eq (by rw [_root_.map_mul,map_ofNat]))
  · exact ((id.smul_eq (by rw [_root_.map_mul,map_ofNat,_root_.map_pow])).add
      ((tr 4).smul_eq (by rw [_root_.map_mul,map_ofNat,_root_.map_pow]))).add (tr 8)

end Carries

/-- Simultaneous evaluation of a coefficient system at any nilpotent h.
The normalization factor c is retained, so no division in R is needed. -/
theorem eval_equations (φ : k →+* R) (h : R) (N : ℕ) (hh : h^N=0) (c : k)
    (M : ℕ → Matrix ι ι R) (H : ℕ → Module.End k (ι → k))
    (w : ℕ → ι → k) (ev : ℕ → k)
    (hM : ∀ j, j<N → Carries φ (M j) (c • H j))
    (he : ∀ n, n<N → ∀ i, (∑ j ∈ range (n+1), H j (w (n-j)) i) =
      ∑ j ∈ range (n+1), ev j * w (n-j) i) :
    (∑ i ∈ range N, h^i • M i) *ᵥ (∑ j ∈ range N, h^j • liftVec φ (w j)) =
      (φ c * ∑ i ∈ range N, h^i * φ (ev i)) • (∑ j ∈ range N, h^j • liftVec φ (w j)) := by
  classical
  let F := fun i j : ℕ => h^(i+j) • (M i *ᵥ liftVec φ (w j))
  let G := fun i j : ℕ => h^(i+j) • (φ c • (φ (ev i) • liftVec φ (w j)))
  have hf (i j : ℕ) (hij : N ≤ i+j) : F i j=0 := by
    simp only [F,pow_eq_zero_of_le hij hh,zero_smul]
  have hg (i j : ℕ) (hij : N ≤ i+j) : G i j=0 := by
    simp only [G,pow_eq_zero_of_le hij hh,zero_smul]
  have eqF : (∑ i ∈ range N, h^i • M i) *ᵥ (∑ j ∈ range N, h^j • liftVec φ (w j)) =
      ∑ i ∈ range N, ∑ j ∈ range N, F i j := by
    rw [←Matrix.toLin'_apply,map_sum (Matrix.toLin' : Matrix ι ι R ≃ₗ[R] Module.End R (ι → R)),
      LinearMap.sum_apply]
    apply sum_congr rfl
    intro i _
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [Matrix.toLin'_apply,smul_mulVec_assoc,mulVec_smul,smul_smul,←pow_add]
  have eqG : (φ c * ∑ i ∈ range N, h^i * φ (ev i)) • (∑ j ∈ range N, h^j • liftVec φ (w j)) =
      ∑ i ∈ range N, ∑ j ∈ range N, G i j := by
    rw [mul_sum,Finset.sum_smul]
    apply sum_congr rfl
    intro i _
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    simp only [G,pow_add,smul_smul]
    congr 1
    ring
  rw [eqF,eqG,TruncatedBCH.triangular N F hf,TruncatedBCH.triangular N G hg]
  apply sum_congr rfl
  intro n hn
  have en := mem_range.mp hn
  funext i
  have term (j : ℕ) (hj : j ∈ range (n+1)) :
      F j (n-j) i = h^n * φ c * φ (H j (w (n-j)) i) := by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    dsimp only [F]
    rw [Nat.add_sub_of_le hj',hM j (lt_of_le_of_lt hj' en)]
    simp only [liftVec,Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul,map_mul,mul_assoc]
  have term' (j : ℕ) (hj : j ∈ range (n+1)) :
      G j (n-j) i = h^n * φ c * φ (ev j * w (n-j) i) := by
    dsimp only [G]
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
    simp only [liftVec,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]
  rw [Finset.sum_apply,Finset.sum_apply,sum_congr rfl term,sum_congr rfl term',←mul_sum,←mul_sum,
    ←map_sum,←map_sum,he n en i]

omit [Fintype ι] in
theorem reduction (φ : k →+* R) (ρ : R →+* k) (hφ : ∀ x, ρ (φ x)=x)
    (h : R) (hh : ρ h=0) (N : ℕ) (w : ℕ → ι → k) (i : ι) :
    ρ ((∑ j ∈ range (N+1), h^j • liftVec φ (w j)) i) = w 0 i := by
  rw [sum_range_succ']
  simp [Finset.sum_apply,liftVec,hφ,hh,pow_succ]

end Heisenberg.JetEvaluation
