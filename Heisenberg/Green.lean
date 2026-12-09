import Heisenberg.Neighbors
import Heisenberg.Lattice
import Heisenberg.Annihilator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Exponent

namespace Heisenberg

variable {p : ℕ} [Fact p.Prime]

/-- Integer Laplacian evaluated at a vertex using just the six incident edges. -/
def lapValue (t : ZMod p) (f : Vertex p → ℤ) (v : Vertex p) : ℤ :=
  6*f v - ∑ i : Fin 6, f (six t v i)

theorem lapValue_eq (hp : 5 ≤ p) (t : ZMod p) (f : Vertex p → ℤ) (v : Vertex p) :
    (laplacian p t).mulVec f v = lapValue t f v := by
  classical
  have ent (w : Vertex p) : laplacian p t v w * f w =
      (if w = v then 6*f w else 0) - (if (graph p t).Adj v w then f w else 0) := by
    by_cases h : w = v <;> by_cases h' : (graph p t).Adj v w <;>
      simp [laplacian,h,Ne.symm,h',sub_mul]
  change (∑ w, laplacian p t v w * f w) = _
  simp_rw [ent]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, lapValue, sub_right_inj]
  rw [← Finset.sum_filter]
  have eqS : Finset.univ.filter ((graph p t).Adj v) = Finset.univ.image (six t v) := by
    ext w
    simp [adj_iff_six]
  rw [eqS, Finset.sum_image (six_injective hp t v).injOn]

/-- A direct arithmetic expression for evaluating finite certificates. -/
def sixTerm (t : ZMod p) (f : Vertex p → ℤ) (v : Vertex p) : ℤ :=
  6*f v - (f (stepA v) + f (stepB v) + f (stepC t v) +
    f (backA v) + f (backB v) + f (backC t v))

theorem lapValue_sixTerm (t : ZMod p) (f : Vertex p → ℤ) (v : Vertex p) :
    lapValue t f v = sixTerm t f v := by
  simp [lapValue,sixTerm,Fin.sum_univ_succ,six]
  ring

/-- Coordinates of the left translate a⁻¹v for the Heisenberg group law. -/
def relative (a v : Vertex p) : Vertex p :=
  (v.1-a.1, v.2.1-a.2.1, v.2.2-a.2.2-a.1*(v.2.1-a.2.1))

theorem relative_eq (a v : Vertex p) : relative a v = origin p ↔ v = a := by
  rcases a with ⟨a,b,c⟩
  rcases v with ⟨x,y,z⟩
  simp [relative,origin,sub_eq_zero]
  rintro rfl rfl
  simp [sub_eq_zero]

theorem relative_six (a v : Vertex p) (t : ZMod p) (i : Fin 6) :
    relative a (six t v i) = six t (relative a v) i := by
  obtain ⟨x,y,z⟩ := v
  obtain ⟨a,b,c⟩ := a
  fin_cases i <;> simp [relative, six, stepA, stepB, stepC, backA, backB, backC]
    <;> (try constructor) <;> (try constructor) <;> ring

/-- Matrix obtained by translating a single Green function and pinning at the root. -/
def greenMatrix (f : Vertex p → ℤ) : Matrix (NonRoot p) (NonRoot p) ℤ :=
  fun i j => f (relative j.val i.val) - f i.val - (f (relative j.val (origin p)) - f (origin p))

theorem green_identity (hp : 5 ≤ p) (t : ZMod p) (f : Vertex p → ℤ) (d n : ℕ)
    (h : ∀ v, lapValue t f v = (if v=origin p then (n*d:ℕ) else 0) - (d:ℤ)) :
    reducedLaplacian p t * greenMatrix f = (n*d) • (1 : Matrix (NonRoot p) (NonRoot p) ℤ) := by
  classical
  ext i j
  let g (v : Vertex p) : ℤ :=
    f (relative j.val v) - f v - (f (relative j.val (origin p)) - f (origin p))
  have hg : Lattice.zeroExtend (origin p) (fun k => greenMatrix f k j) = g := by
    funext v
    by_cases hv : v = origin p
    · subst v; simp [g]
    · simp [Lattice.zeroExtend,hv,g,greenMatrix]
  change (reducedLaplacian p t).mulVecLin (fun k => greenMatrix f k j) i = _
  unfold reducedLaplacian
  rw [← Lattice.reduced_action, hg]
  change (laplacian p t).mulVec g i.val = _
  rw [lapValue_eq hp]
  have hdif : lapValue t g i.val = lapValue t f (relative j.val i.val) - lapValue t f i.val := by
    simp [lapValue,g,relative_six,Finset.sum_sub_distrib]
    ring
  rw [hdif,h,h,if_neg i.property]
  simp only [relative_eq]
  by_cases hij : i=j
  · subst j; simp [Matrix.one_apply]
  · have hv : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    simp [hv,Matrix.one_apply,hij]

/-- A nonzero integer annihilator makes an integral matrix cokernel finite:
every class has a representative with coordinates between zero and n−1. -/
theorem coker_finite_of_annihilator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (n : ℕ) (hn : n ≠ 0) (h : ∀ z : MatrixCoker A, n • z = 0) :
    Finite (MatrixCoker A) := by
  letI : NeZero n := ⟨hn⟩
  let q := (LinearMap.range A.mulVecLin).mkQ
  let f (u : ι → ZMod n) := q (fun i => (u i).val)
  apply Finite.of_surjective f
  intro y
  refine Submodule.Quotient.induction_on _ y ?_
  intro x
  let r (i : ι) : ℤ := ((x i : ZMod n).val : ℤ)
  have hd (i : ι) : (n:ℤ) ∣ x i - r i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [r])
  choose b hb using hd
  have hx : x-r = n • b := by funext i; simpa [nsmul_eq_mul] using hb i
  refine ⟨fun i => (x i : ZMod n), ?_⟩
  change q r = q x
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← map_sub, hx, map_nsmul, h]

theorem reduced_symm (t : ZMod p) : (reducedLaplacian p t).transpose = reducedLaplacian p t := by
  ext i j
  change laplacian p t j.val i.val = laplacian p t i.val j.val
  by_cases h : i=j
  · subst j; rfl
  · have hv : i.val ≠ j.val := fun a => h (Subtype.ext a)
    by_cases ha : (graph p t).Adj i.val j.val
    · simp [laplacian,hv,Ne.symm hv,ha,ha.symm]
    · have hb : ¬ (graph p t).Adj j.val i.val := fun a => ha a.symm
      simp [laplacian,hv,Ne.symm hv,ha,hb]

/-- Transposing a right inverse up to scalar gives injectivity for a symmetric
integer presentation. -/
theorem injective_of_certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) (ha : A.transpose = A) (n : ℕ) (hn : n ≠ 0)
    (hab : A*B = n • 1) : Function.Injective A.mulVecLin := by
  have hl : B.transpose * A = n • 1 := by
    simpa [Matrix.transpose_mul, ha] using congrArg Matrix.transpose hab
  intro x y he
  have hv := congrArg B.transpose.mulVec he
  change B.transpose.mulVec (A.mulVec x) = B.transpose.mulVec (A.mulVec y) at hv
  simp only [Matrix.mulVec_mulVec, hl, Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at hv
  funext i
  have hi := congrFun hv i
  change n • x i = n • y i at hi
  simp only [nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn) hi

/-- If the scaled inverse has a p-adic unit entry, its denominator gives
the exact exponent on the p-primary subgroup of the integer cokernel. -/
theorem certificate_exponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) [Finite (MatrixCoker A)]
    (hinj : Function.Injective A.mulVecLin) (k d : ℕ) (hd : ¬p ∣ d)
    (hB : A*B = (p^k*d) • (1 : Matrix ι ι ℤ))
    (i j : ι) (hunit : ¬ (p:ℤ) ∣ B i j) :
    AddMonoid.exponent (pPrimary p (MatrixCoker A)) = p^k := by
  have upper := (primary_annihilator_iff_matrix A (p^k)).mpr ⟨d,hd,B,hB⟩
  apply Nat.dvd_antisymm (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr upper)
  let a := AddMonoid.exponent (pPrimary p (MatrixCoker A))
  obtain ⟨b,hb,C,hC⟩ := (primary_annihilator_iff_matrix A a).mp
    (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp dvd_rfl)
  have cancel (U V : Matrix ι ι ℤ) (h : A*U=A*V) : U=V := by
    ext i j
    have same : A.mulVecLin (fun w => U w j) = A.mulVecLin (fun w => V w j) :=
      funext (fun w => congrArg (fun M : Matrix ι ι ℤ => M w j) h)
    exact congrFun (hinj same) i
  have hm : (a*b) • B = (p^k*d) • C := by
    apply cancel
    rw [Matrix.mul_smul, Matrix.mul_smul, hB, hC, smul_smul, smul_smul, Nat.mul_comm (a*b)]
  have val := congrArg (fun M : Matrix ι ι ℤ => M i j) hm
  change (a*b) • B i j = (p^k*d) • C i j at val
  simp only [nsmul_eq_mul] at val
  have hab : p^k ∣ (a*b) * (B i j).natAbs := by
    refine ⟨d * (C i j).natAbs, ?_⟩
    simpa [Int.natAbs_mul, Int.natAbs_pow, Nat.mul_assoc] using congrArg Int.natAbs val
  have hp := (Fact.out : p.Prime)
  have hc : (p^k).Coprime (B i j).natAbs :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hunit (Int.natCast_dvd.mpr h))).pow_left k
  exact ((hp.coprime_iff_not_dvd.mpr hb).pow_left k).dvd_of_dvd_mul_right
    (hc.dvd_of_dvd_mul_right hab)

/-- A single certified integer function can determine the exact primary exponent
without computing invariant factors. -/
theorem exponent_from_green (hp : 5 ≤ p) (t : ZMod p) (f : Vertex p → ℤ) (k d : ℕ)
    (hd : ¬p ∣ d) (hn : p^k*d ≠ 0)
    (h : ∀ v, lapValue t f v = (if v=origin p then (p^k*d:ℕ) else 0) - (d:ℤ))
    (i j : NonRoot p) (hu : ¬(p:ℤ) ∣ greenMatrix f i j) :
    AddMonoid.exponent (Primary p t) = p^k := by
  have hg := green_identity hp t f d (p^k) h
  let A := reducedLaplacian p t
  letI := coker_finite_of_annihilator A (p^k*d) hn
    ((coker_annihilator_iff A _).mpr ⟨greenMatrix f,hg⟩)
  have hi := injective_of_certificate A (greenMatrix f) (reduced_symm t) _ hn hg
  exact certificate_exponent A _ hi k d hd hg i j hu

end Heisenberg
