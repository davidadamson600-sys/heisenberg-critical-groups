import Heisenberg.AbelianGraphLift
import Heisenberg.CentralRank

namespace Heisenberg.AbelianPairing

open GraphPairings Symbol CentralRank
noncomputable section

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]

/-- The genuine representation of a group element in the Schrödinger block. -/
def vertexUnit (ψ : AddChar (ZMod p) O) (g : Vertex p) : (BlockOp p O)ˣ :=
  scalarUnit ψ ^ g.2.2.val * phaseUnit ψ ^ g.2.1.val * shiftUnit ^ g.1.val

private theorem shift_pow (n : ℕ) (f : ZMod p → O) (x : ZMod p) :
    ((shiftUnit ^ n : (BlockOp p O)ˣ) : BlockOp p O) f x=f (x+n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change ((shiftUnit ^ n : (BlockOp p O)ˣ) : BlockOp p O)
      (((shiftUnit : (BlockOp p O)ˣ) : BlockOp p O) f) x = _
    rw [ih]
    simp [shiftUnit,translateOp,add_assoc]

private theorem phase_pow (ψ : AddChar (ZMod p) O) (n : ℕ) (f : ZMod p → O) (x : ZMod p) :
    ((phaseUnit ψ ^ n : (BlockOp p O)ˣ) : BlockOp p O) f x=ψ (x*n)*f x := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change ((phaseUnit ψ ^ n : (BlockOp p O)ˣ) : BlockOp p O) ((phaseUnit ψ : BlockOp p O) f) x=_
    rw [ih]
    change ψ (x*n)*(ψ x*f x)=_
    simp [mul_add,AddChar.map_add_eq_mul,mul_assoc]

private theorem scalar_pow (ψ : AddChar (ZMod p) O) (n : ℕ) (f : ZMod p → O) (x : ZMod p) :
    ((scalarUnit ψ ^ n : (BlockOp p O)ˣ) : BlockOp p O) f x=ψ (n:ZMod p)*f x := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change ((scalarUnit ψ ^ n : (BlockOp p O)ˣ) : BlockOp p O) ((scalarUnit ψ : BlockOp p O) f) x=_
    rw [ih]
    change ψ (n:ZMod p)*(ψ 1*f x)=_
    simp [AddChar.map_add_eq_mul,mul_assoc]

theorem vertex_action (ψ : AddChar (ZMod p) O) (g : Vertex p) (f : ZMod p → O) (x : ZMod p) :
    (vertexUnit ψ g : BlockOp p O) f x=ψ (g.2.2+x*g.2.1)*f (x+g.1) := by
  unfold vertexUnit
  rw [Units.val_mul,Units.val_mul,Module.End.mul_apply,Module.End.mul_apply,
    scalar_pow,phase_pow,shift_pow]
  simp [AddChar.map_add_eq_mul,mul_assoc]

theorem vertex_star_action (ψ : AddChar (ZMod p) O) (g : Vertex p) (f : ZMod p → O) (x : ZMod p) :
    (↑(vertexUnit ψ g)⁻¹ : BlockOp p O) f x=ψ (-(g.2.2+(x-g.1)*g.2.1))*f (x-g.1) := by
  have h := congrArg (fun A : BlockOp p O => A f (x-g.1)) (Units.mul_inv (vertexUnit ψ g))
  change (vertexUnit ψ g : BlockOp p O) ((↑(vertexUnit ψ g)⁻¹ : BlockOp p O) f) (x-g.1) =
    f (x-g.1) at h
  rw [vertex_action,sub_add_cancel] at h
  rw [←h,←mul_assoc,←AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one,one_mul]

theorem vertex_step (ψ : AddChar (ZMod p) O) (g : Vertex p) :
    vertexUnit ψ (stepA g) = vertexUnit ψ g * shiftUnit := by
  apply Units.ext
  apply LinearMap.ext
  intro f
  funext x
  rw [Units.val_mul,Module.End.mul_apply,vertex_action,vertex_action]
  obtain ⟨u,v,w⟩ := g
  simp [stepA,shiftUnit,translateOp,add_assoc]

theorem shift_period :
    ((shiftUnit : (BlockOp p O)ˣ) : BlockOp p O)^p=1 := by
  apply LinearMap.ext
  intro f
  funext x
  simpa using shift_pow p f x

theorem phase_period (ψ : AddChar (ZMod p) O) :
    (phaseUnit ψ : BlockOp p O)^p=1 := by
  apply LinearMap.ext
  intro f
  funext x
  simpa using phase_pow ψ p f x

def represented (ψ : AddChar (ZMod p) O) (starred : Bool) (v : Source p) : BlockOp p O :=
  ∑ g, spread v g • (↑(if starred then (vertexUnit ψ g)⁻¹ else vertexUnit ψ g) : BlockOp p O)

private theorem shift_sum (v : Vertex p → ℤ) (F : Vertex p → BlockOp p O) :
    (∑ i, v (backA i) • F i) = ∑ i, v i • F (stepA i) := by
  let e := Equiv.addRight ((1,0,0):Vertex p)
  rw [←Equiv.sum_comp e (fun i => v (backA i) • F i)]
  apply Finset.sum_congr rfl
  rintro ⟨x,y,z⟩ _
  simp [e,backA,stepA]

theorem represented_step (ψ : AddChar (ZMod p) O) (v : Div p) (d : ℕ) :
    represented ψ false (graphLift p (d+1) v) =
      represented ψ false (graphLift p d v) * (((shiftUnit : (BlockOp p O)ˣ) : BlockOp p O)-1) := by
  simp only [represented,graphLift_step,sub_smul,Finset.sum_sub_distrib,shift_sum,vertex_step,
    Bool.false_eq_true,if_false,Units.val_mul,mul_sub,mul_one,Finset.sum_mul,smul_mul_assoc]

theorem represented_star_step (ψ : AddChar (ZMod p) O) (v : Div p) (d : ℕ) :
    represented ψ true (graphLift p (d+1) v) =
      ((↑(shiftUnit : (BlockOp p O)ˣ)⁻¹ : BlockOp p O)-1) * represented ψ true (graphLift p d v) := by
  simp only [represented,graphLift_step,sub_smul,Finset.sum_sub_distrib,shift_sum,vertex_step,
    if_true,mul_inv_rev,Units.val_mul,sub_mul,one_mul,Finset.mul_sum,mul_smul_comm,smul_sub]

end
end Heisenberg.AbelianPairing
