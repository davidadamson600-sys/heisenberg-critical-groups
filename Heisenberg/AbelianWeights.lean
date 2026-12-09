import Heisenberg.AbelianOperators
import Heisenberg.AbelianSymbol

namespace Heisenberg.AbelianPairing

open GraphPairings Symbol CentralRank
noncomputable section

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]

private def linearPart (ψ : AddChar (ZMod p) O) (g : Vertex p) : BlockOp p O :=
  (g.1.val:ℤ) • (((shiftUnit : (BlockOp p O)ˣ) : BlockOp p O)-1) +
  (g.2.1.val:ℤ) • ((phaseUnit ψ : BlockOp p O)-1)

private theorem vertex_second (ψ : AddChar (ZMod p) O) (g : Vertex p) :
    W ψ 2 ((vertexUnit ψ g : BlockOp p O)-1-linearPart ψ g) := by
  simpa only [linearPart,vertexUnit,Units.val_mul,Units.val_pow_eq_pow_val,natCast_zsmul]
    using linear_word shiftUnit (phaseUnit ψ) (scalarUnit ψ) (coeffs O (BlockOp p O))
      g.1.val g.2.1.val g.2.2.val

private theorem vertex_first (ψ : AddChar (ZMod p) O) (g : Vertex p) :
    W ψ 1 ((vertexUnit ψ g : BlockOp p O)-1) := by
  let L := filtered shiftUnit (phaseUnit ψ) (scalarUnit ψ) (coeffs O (BlockOp p O)) 1
  have hl : linearPart ψ g ∈ L :=
    L.add_mem (L.zsmul_mem (show W ψ 1 (((shiftUnit : (BlockOp p O)ˣ) : BlockOp p O)-1)
      from Weight.first) _) (L.zsmul_mem (show W ψ 1 ((phaseUnit ψ : BlockOp p O)-1)
      from Weight.second) _)
  simpa using Weight.add (Weight.down (vertex_second ψ g)) hl

private theorem vertex_inverse_zero (ψ : AddChar (ZMod p) O) (g : Vertex p) :
    W ψ 0 (↑(vertexUnit ψ g)⁻¹ : BlockOp p O) := by
  let G := Subgroup.closure ({shiftUnit,phaseUnit ψ,scalarUnit ψ} : Set (BlockOp p O)ˣ)
  have ha : shiftUnit ∈ G := Subgroup.subset_closure (by simp)
  have hb : phaseUnit ψ ∈ G := Subgroup.subset_closure (by simp)
  have hz : scalarUnit ψ ∈ G := Subgroup.subset_closure (by simp)
  exact Weight.group (G.inv_mem (G.mul_mem (G.mul_mem (G.pow_mem hz _) (G.pow_mem hb _))
    (G.pow_mem ha _)))

private theorem spread_weight (ψ : AddChar (ZMod p) O) (v : Source p)
    (A L : Vertex p → BlockOp p O) (d : ℕ)
    (h : ∀ g, W ψ d (A g - 1 - L g)) :
    W ψ d ((∑ g, spread v g • A g) - ∑ g, spread v g • L g) := by
  let F := filtered shiftUnit (phaseUnit ψ) (scalarUnit ψ) (coeffs O (BlockOp p O)) d
  have hs : (∑ g, spread v g • (A g - 1 - L g)) ∈ F :=
    F.sum_mem (fun g _ => F.zsmul_mem (h g) _)
  simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,spread_sum,zero_smul,sub_zero] at hs
  exact hs

/-- Integral divisors of total degree zero have weight one in both the
ordinary and reversed central representation. -/
theorem represented_one (ψ : AddChar (ZMod p) O) (v : Source p) (s : Bool) :
    W ψ 1 (represented ψ s v) := by
  let A := fun g => (↑(if s then (vertexUnit ψ g)⁻¹ else vertexUnit ψ g):BlockOp p O)
  have h (g : Vertex p) : W ψ 1 (A g-1-(0:BlockOp p O)) := by
    rw [sub_zero]
    cases s
    · exact vertex_first ψ g
    · exact inverse_first (vertex_inverse_zero ψ g) (vertex_first ψ g)
  simpa only [smul_zero,Finset.sum_const_zero,sub_zero] using
    spread_weight ψ v A (fun _ => 0) 1 h

/-- The integral high-degree lift has the correct operator weight, including
after applying the involution on the first pairing argument. -/
theorem graphLift_weight (ψ : AddChar (ZMod p) O) (v : Div p) (d : ℕ) (s : Bool) :
    W ψ (d+1) (represented ψ s (graphLift p d v)) := by
  induction d with
  | zero => exact represented_one ψ _ _
  | succ d ih =>
    cases s
    · rw [represented_step]
      exact Weight.mul ih Weight.first
    · rw [represented_star_step]
      have hi : W ψ 0 (↑(shiftUnit : (BlockOp p O)ˣ)⁻¹ : BlockOp p O) :=
        Weight.group (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
      rw [Nat.add_comm (d+1) 1]
      exact Weight.mul (inverse_first hi Weight.first) ih

private theorem linear_sum_weight (ψ : AddChar (ZMod p) O) (v : Source p)
    (hx : firstX (projectIntegral p v)=0) (hy : firstY (projectIntegral p v)=0) :
    W ψ 2 (∑ g, spread v g • linearPart ψ g) := by
  have h₁ : (p:ℤ) ∣ (∑ g : Vertex p, spread v g * (g.1.val:ℤ)) := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [firstX,mom,coeffAt,numerator_coeff,coord,projectIntegral,Fintype.sum_prod_type,
      Finset.sum_mul] using hx
  have h₂ : (p:ℤ) ∣ (∑ g : Vertex p, spread v g * (g.2.1.val:ℤ)) := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [firstY,mom,coeffAt,numerator_coeff,coord,projectIntegral,Fintype.sum_prod_type,
      Finset.sum_mul] using hy
  simp only [linearPart,smul_add,smul_smul,Finset.sum_add_distrib,←Finset.sum_smul]
  exact Weight.add (multiple_second shift_period Weight.first h₁)
    (multiple_second (phase_period ψ) Weight.second h₂)

/-- The two first moments vanish on the top radical. This is the exact
integral consequence for both central operator factors used in Section 7. -/
theorem represented_two (ψ : AddChar (ZMod p) O) (v : Source p) (s : Bool)
    (hx : firstX (projectIntegral p v)=0) (hy : firstY (projectIntegral p v)=0) :
    W ψ 2 (represented ψ s v) := by
  have hL := linear_sum_weight ψ v hx hy
  cases s
  · have h := spread_weight ψ v (fun g => (vertexUnit ψ g : BlockOp p O))
      (linearPart ψ) 2 (vertex_second ψ)
    simpa only [sub_add_cancel] using Weight.add h hL
  · let L := fun g => -linearPart ψ g
    have h := spread_weight ψ v (fun g => (↑(vertexUnit ψ g)⁻¹ : BlockOp p O))
      L 2 (fun g => inverse_second (vertex_inverse_zero ψ g) (vertex_first ψ g) (vertex_second ψ g))
    have hL' : W ψ 2 (∑ g, spread v g • L g) := by
      simpa only [L,smul_neg,Finset.sum_neg_distrib] using Weight.neg hL
    simpa only [sub_add_cancel] using Weight.add h hL'

end
end Heisenberg.AbelianPairing
