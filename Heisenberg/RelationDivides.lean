import Heisenberg.CentralCharacter
import Heisenberg.AbelianOperators
import Heisenberg.CentralLattice

namespace Heisenberg.CentralCharacter

open AbelianValuation AbelianPairing TreeProduct Symbol

variable {p : ℕ} [hp : Fact p.Prime]

/-- The zero scalar relation is the signed central block already over the
coefficient ring, before any field extension or inversion. -/
theorem relation_matrix {O : Type*} [CommRing O] (ψ : AddChar (ZMod p) O) (t : ZMod p) :
    LinearMap.toMatrix' (CentralRank.relation ψ t 0) = -centralMatrix (ψ 1) t 1 := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro f
  change CentralRank.relation ψ t 0 f = (-centralMatrix (ψ 1) t 1).mulVec f
  rw [←ScaledGrid.signed_mulVec]
  simp only [CentralRank.relation,zero_mul,map_zero,sub_zero]
  funext x
  let u := Symbol.diagonal shiftUnit (phaseUnit ψ) (scalarUnit ψ) t.val
  have hu : u = vertexUnit ψ (1,1,t) := by
    simp only [u,Symbol.diagonal,vertexUnit,ZMod.val_one'' hp.out.ne_one,pow_one]
  change ((f (x+1)+f (x+ -1) - (2:ℕ) • f x) + (ψ x*f x+ψ (-x)*f x - (2:ℕ) • f x)) +
    ((u : BlockOp p O) f x + (↑u⁻¹ : BlockOp p O) f x - (2:ℕ) • f x) = _
  rw [hu,vertex_action,vertex_star_action]
  simp only [mul_one,show t+x=x+t by ring,show -(t+(x-1)) = -x+1-t by ring,
    ScaledGrid.signed,nsmul_eq_mul, Nat.cast_ofNat, ←sub_eq_add_neg]
  ring

private theorem adjugate_right {ι O : Type*} [Fintype ι] [DecidableEq ι] [CommRing O]
    (M A : Matrix ι ι O) : A.det ∣ Matrix.trace (M * (-A) * A.adjugate) := by
  rw [Matrix.mul_assoc, Matrix.neg_mul,Matrix.mul_adjugate,Matrix.mul_neg,Matrix.mul_smul,
    Matrix.mul_one,Matrix.trace_neg,Matrix.trace_smul,smul_eq_mul]
  exact dvd_neg.mpr (dvd_mul_right _ _)

/-- A right multiple of the relation contributes a determinant multiple
to the integral Cramer numerator. No nonsingularity assumption is needed. -/
theorem relation_dvd (t : ZMod p) (r v : BlockOp p (Order p)) :
    (centralMatrix (root p) t 1).det ∣
      Matrix.trace (LinearMap.toMatrix' (v * (r * CentralRank.relation (χ p) t 0)) *
        (centralMatrix (root p) t 1).adjugate) := by
  rw [←mul_assoc,LinearMap.toMatrix'_mul,relation_matrix,χ_one]
  exact adjugate_right (LinearMap.toMatrix' (v*r)) (centralMatrix (root p) t 1)

end Heisenberg.CentralCharacter
