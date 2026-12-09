import Heisenberg.Green
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Finite

namespace Heisenberg.GreenLayer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem evaluate_certificate (A B : Matrix ι ι ℤ) (a : ℕ)
    (h : A*B = a • 1) (x : ι → ℤ) : A.mulVecLin (B.mulVecLin x) = a • x := by
  change A.mulVec (B.mulVec x) = _
  rw [Matrix.mulVec_mulVec, h, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]

theorem reverse_certificate (A B : Matrix ι ι ℤ) (a : ℕ)
    (hinj : Function.Injective A.mulVecLin) (h : A*B = a • 1) : B*A = a • 1 := by
  have key : A*(B*A) = A*(a • (1 : Matrix ι ι ℤ)) := by
    rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  have hj : A.mulVecLin (fun i => (B*A) i j) = A.mulVecLin (fun i => (a • (1:Matrix ι ι ℤ)) i j) :=
    funext (fun i => congrArg (fun M : Matrix ι ι ℤ => M i j) key)
  exact congrFun (hinj hj) i

/-- For AB=BA=pnI the p-divisibility of Bx detects exactly
whether n times the class of x vanishes in the integral cokernel. -/
theorem scaled_class_iff (A B : Matrix ι ι ℤ) (p n : ℕ) (hp : p ≠ 0) (hn : n ≠ 0)
    (hAB : A*B = (p*n) • 1) (hBA : B*A = (p*n) • 1) (x : ι → ℤ) :
    n • ((LinearMap.range A.mulVecLin).mkQ x) = 0 ↔ ∀ i, (p:ℤ) ∣ B.mulVecLin x i := by
  change ((LinearMap.range A.mulVecLin).mkQ (n • x) = 0) ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y,hy⟩ i
    have h := evaluate_certificate B A (p*n) hBA y
    rw [hy, map_nsmul] at h
    have hi := congrFun h i
    change n • (B.mulVecLin x i) = (p*n) • y i at hi
    simp only [nsmul_eq_mul, Nat.cast_mul] at hi
    refine ⟨y i, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn) ?_⟩
    rw [hi]
    ring
  · intro h
    choose y hy using h
    have he : B.mulVecLin x = p • y := funext hy
    have hf := evaluate_certificate A B (p*n) hAB x
    rw [he, map_nsmul, mul_smul] at hf
    refine ⟨y, ?_⟩
    funext i
    have hi := congrFun hf i
    change p • A.mulVecLin y i = p • (n • x) i at hi
    simp only [nsmul_eq_mul] at hi
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp) hi

def reduce (p : ℕ) : (ι → ℤ) →ₗ[ℤ] (ι → ZMod p) where
  toFun x i := (x i : ZMod p)
  map_add' _ _ := funext (fun _ => Int.cast_add ..)
  map_smul' n x := by ext i; simp [zsmul_eq_mul]

/-- The image of n on the integer cokernel is exactly the image of its scaled
inverse B modulo p. The two groups are compared as integer modules. -/
noncomputable def layerEquiv (A B : Matrix ι ι ℤ) (p n : ℕ) (hp : p ≠ 0) (hn : n ≠ 0)
    (hinj : Function.Injective A.mulVecLin) (hAB : A*B = (p*n) • 1) :
    LinearMap.range (n • (LinearMap.range A.mulVecLin).mkQ) ≃ₗ[ℤ]
      LinearMap.range ((reduce p).comp B.mulVecLin) := by
  let f := n • (LinearMap.range A.mulVecLin).mkQ
  let g := (reduce p).comp B.mulVecLin
  have hker : LinearMap.ker f = LinearMap.ker g := by
    ext x
    change n • ((LinearMap.range A.mulVecLin).mkQ x) = 0 ↔
      (fun i => (B.mulVecLin x i : ZMod p)) = 0
    rw [scaled_class_iff A B p n hp hn hAB (reverse_certificate A B _ hinj hAB)]
    constructor
    · intro h; exact funext (fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i))
    · intro h i; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
  exact f.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans g.quotKerEquivRange)

end Heisenberg.GreenLayer
