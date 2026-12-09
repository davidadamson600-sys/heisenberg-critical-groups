import Heisenberg.FourierSums
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace Heisenberg.FourierSums
open Matrix

variable {p : ℕ} [Fact p.Prime] {D K : Type*} [CommRing D] [Field K]
  {ι : D →+* K} {ψ : AddChar (ZMod p) K} {α : Type*} [Fintype α] [DecidableEq α]

/-- Apply Cramer's rule over the ring of integral Fourier polynomials, then
specialize at each frequency. The determinant is allowed to vary with u. -/
theorem cramer_integral (A : ZMod p → Matrix α α K) (b : ZMod p → α → K)
    (hA : ∀ i j, Integral ι ψ (fun u => A u i j))
    (hb : ∀ i, Integral ι ψ (fun u => b u i)) (i : α) :
    Integral ι ψ (fun u => Matrix.cramer (A u) (b u) i) := by
  let R := ringOf ι ψ
  let M : Matrix α α R := fun i j => ⟨fun u => A u i j,hA i j⟩
  let v : α → R := fun i => ⟨fun u => b u i,hb i⟩
  let ev (u : ZMod p) : R →+* K := (Pi.evalRingHom _ u).comp R.subtype
  have e : (fun u => Matrix.cramer (A u) (b u) i) =
      ((M.updateCol i v).det.val : ZMod p → K) := by
    funext u
    change Matrix.cramer (A u) (b u) i = ev u (M.updateCol i v).det
    rw [Matrix.cramer_apply,RingHom.map_det]
    congr 1
    ext j k
    by_cases h : k=i
    · subst k
      simp only [Matrix.updateCol_self,RingHom.mapMatrix_apply,Matrix.map_apply]
      rfl
    · simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.updateCol_ne h]
      rfl
  rw [e]
  exact (M.updateCol i v).det.property

theorem cramer_solution (A : Matrix α α K) (b y : α → K) (hy : A.mulVec y = b) (i : α) :
    Matrix.cramer A b i = A.det * y i := by
  rw [←hy,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
    Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  rfl

end Heisenberg.FourierSums
