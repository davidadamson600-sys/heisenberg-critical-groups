import Heisenberg.BlockRepresentation
import Heisenberg.CentralDifferences
import Heisenberg.AbelianWeights

namespace Heisenberg.AbelianPairing

open GraphPairings Symbol CentralRank

noncomputable section

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]

theorem full_weight (ψ : AddChar (ZMod p) O) (s : Bool) (x : Vertex p → ℤ) :
    W ψ 0 (full ψ s x) := by
  let L := filtered shiftUnit (phaseUnit ψ) (scalarUnit ψ) (coeffs O (BlockOp p O)) 0
  let G := Subgroup.closure ({shiftUnit,phaseUnit ψ,scalarUnit ψ} : Set (BlockOp p O)ˣ)
  refine L.sum_mem fun g _ => L.zsmul_mem (Weight.group ?_) _
  have hg : vertexUnit ψ g ∈ G := by
    exact G.mul_mem (G.mul_mem (G.pow_mem (Subgroup.subset_closure (by simp)) _)
      (G.pow_mem (Subgroup.subset_closure (by simp)) _))
      (G.pow_mem (Subgroup.subset_closure (by simp)) _)
  cases s
  · exact hg
  · exact G.inv_mem hg

theorem full_weight_one (ψ : AddChar (ZMod p) O) (s : Bool) (x : Vertex p → ℤ)
    (hx : ∑ v, x v=0) : W ψ 1 (full ψ s x) := by
  let v : Lattice.DivZero (Vertex p) := ⟨x,hx⟩
  let w := Lattice.divisorCoords (origin p) v
  have hw : spread w = x :=
    congrArg Subtype.val ((Lattice.divisorCoords (origin p)).symm_apply_apply v)
  rw [←hw,full_spread]
  exact represented_one ψ w s

private theorem back_center (ψ : AddChar (ZMod p) O) (s : Bool) (g : Vertex p) :
    (↑(if s then (vertexUnit ψ (g.1,g.2.1,g.2.2-1))⁻¹
          else vertexUnit ψ (g.1,g.2.1,g.2.2-1)) : BlockOp p O) =
      ψ (if s then 1 else -1) •
        (↑(if s then (vertexUnit ψ g)⁻¹ else vertexUnit ψ g) : BlockOp p O) := by
  apply LinearMap.ext
  intro f
  funext i
  cases s
  · change (vertexUnit ψ (g.1,g.2.1,g.2.2-1) : BlockOp p O) f i =
      ψ (-1) * (vertexUnit ψ g : BlockOp p O) f i
    rw [vertex_action,vertex_action]
    dsimp only
    rw [show g.2.2-1+i*g.2.1= -1+(g.2.2+i*g.2.1) by ring,ψ.map_add_eq_mul,mul_assoc]
  · change (↑(vertexUnit ψ (g.1,g.2.1,g.2.2-1))⁻¹ : BlockOp p O) f i =
      ψ 1 * (↑(vertexUnit ψ g)⁻¹ : BlockOp p O) f i
    rw [vertex_star_action,vertex_star_action]
    dsimp only
    rw [show -(g.2.2-1+(i-g.1)*g.2.1)=1+ -(g.2.2+(i-g.1)*g.2.1) by ring,
      ψ.map_add_eq_mul,mul_assoc]

/-- Right translation by the centre acts by opposite characters in the
two conventions. The coefficient difference is taken before evaluation. -/
theorem full_diff (ψ : AddChar (ZMod p) O) (s : Bool) (x : Vertex p → ℤ) :
    full ψ s (CentralDifferences.diff p x) =
      (ψ (if s then 1 else -1)-1) • full ψ s x := by
  let A := fun g : Vertex p => (↑(if s then (vertexUnit ψ g)⁻¹ else vertexUnit ψ g) : BlockOp p O)
  let e := Equiv.addRight ((0,0,-1):Vertex p)
  have he (g : Vertex p) : e g = (g.1,g.2.1,g.2.2-1) := by
    obtain ⟨a,b,c⟩ := g
    simp [e,sub_eq_add_neg]
  change (∑ g : Vertex p, (x (g.1,g.2.1,g.2.2+1)-x g) • A g) =
    (ψ (if s then 1 else -1)-1) • (∑ g, x g • A g)
  simp only [sub_smul,Finset.sum_sub_distrib,one_smul]
  have hsub (a : O) (b : BlockOp p O) : (a-1) • b = a • b - b := by
    simpa only [one_smul] using sub_smul a (1:O) b
  rw [hsub]
  apply congrArg (fun B => B - ∑ g, x g • A g)
  rw [←Equiv.sum_comp e (fun g : Vertex p => x (g.1,g.2.1,g.2.2+1) • A g),Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [he]
  dsimp only
  rw [sub_add_cancel,show A (g.1,g.2.1,g.2.2-1) = ψ (if s then 1 else -1) • A g from
    back_center ψ s g,smul_comm]

end

end Heisenberg.AbelianPairing
