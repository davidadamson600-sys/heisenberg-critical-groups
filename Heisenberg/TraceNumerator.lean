import Heisenberg.CentralCharacter
import Heisenberg.BlockRepresentation
import Heisenberg.TraceDescent

namespace Heisenberg.CentralCharacter

open AbelianValuation AbelianPairing TreeProduct Symbol Fourier GraphPairings Matrix

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def numerator (t : ZMod p) (u v : BlockOp p (Order p)) : Order p :=
  Matrix.trace (LinearMap.toMatrix' (v*u) * (centralMatrix (root p) t 1).adjugate)

noncomputable def δ (t : ZMod p) : Order p := (centralMatrix (root p) t 1).det

noncomputable def rawN (t : ZMod p) (x y : Source p) : Order p :=
  numerator t (represented (χ p) false x) (represented (χ p) true y)

variable {K : Type*} [Field K] {j : Order p →+* K} {ψ : AddChar (ZMod p) K}

noncomputable def traceQuotient (j : Order p →+* K) (n d : Order p) : K :=
  ∑ s : {s : ZMod p // s≠0}, j (conjugate s.val s.property n) /
    j (conjugate s.val s.property d)

private theorem map_vertex (g : Vertex p) (s : Bool)
    (he : ∀ a, j (χ p a)=ψ a) :
    j.mapMatrix (LinearMap.toMatrix' (↑(if s then (vertexUnit (χ p) g)⁻¹
      else vertexUnit (χ p) g) : BlockOp p (Order p))) =
    LinearMap.toMatrix' (↑(if s then (vertexUnit ψ g)⁻¹ else vertexUnit ψ g) : BlockOp p K) := by
  ext i k
  cases s <;> simp only [RingHom.mapMatrix_apply,Matrix.map_apply,LinearMap.toMatrix'_apply,
    Bool.false_eq_true,if_false,if_true,vertex_action,vertex_star_action,map_mul j,he,
    apply_ite j,map_one,map_zero]

theorem map_represented (he : ∀ a, j (χ p a)=ψ a) (s : Bool) (x : Source p) :
    j.mapMatrix (LinearMap.toMatrix' (represented (χ p) s x)) =
      LinearMap.toMatrix' (represented ψ s x) := by
  simp only [represented,map_sum,map_zsmul]
  exact Finset.sum_congr rfl fun g _ => congrArg (fun A => spread x g • A) (map_vertex g s he)

private theorem trace_map (M : Matrix (ZMod p) (ZMod p) (Order p)) :
    j (Matrix.trace M) = Matrix.trace (j.mapMatrix M) :=
  AddMonoidHom.map_trace j M

theorem trace_fraction [CharZero K] (he : ∀ a, j (χ p a)=ψ a) (t : ZMod p) (x y : Source p) :
    Matrix.trace (LinearMap.toMatrix' (represented ψ true y * represented ψ false x) *
      (centralMatrix (ψ 1) t 1)⁻¹) = j (rawN t x y) / j (δ t) := by
  have hζ : j (root p) = ψ 1 := by simpa only [χ_one] using he 1
  unfold rawN numerator δ
  rw [trace_map,LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul,map_mul,map_mul,
    map_represented he,map_represented he,RingHom.map_adjugate,RingHom.map_det,
    map_centralMatrix,hζ,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]

private theorem trace_scalar {O : Type*} [CommRing O]
    (u v : BlockOp p O) (a b : O) (M : Matrix (ZMod p) (ZMod p) O) :
    Matrix.trace (LinearMap.toMatrix' ((b • v)*(a • u))*M) =
      (a*b)*Matrix.trace (LinearMap.toMatrix' (v*u)*M) := by
  rw [LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul,map_smul,map_smul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem numerator_scalar (t : ZMod p) (u v : BlockOp p (Order p)) (a b : Order p) :
    numerator t (a • u) (b • v) = (a*b)*numerator t u v :=
  trace_scalar u v a b _

end Heisenberg.CentralCharacter
