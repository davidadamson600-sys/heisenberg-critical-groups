import Heisenberg.AbelianOperators

namespace Heisenberg.AbelianPairing

open GraphPairings Symbol

noncomputable section

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]

/-- Evaluate an arbitrary integral group-algebra element on the central
block, optionally reversing each group element. -/
def full (ψ : AddChar (ZMod p) O) (s : Bool) (x : Vertex p → ℤ) : BlockOp p O :=
  ∑ g, x g • (↑(if s then (vertexUnit ψ g)⁻¹ else vertexUnit ψ g) : BlockOp p O)

theorem full_spread (ψ : AddChar (ZMod p) O) (s : Bool) (v : Source p) :
    full ψ s (spread v) = represented ψ s v := rfl

theorem full_add (ψ : AddChar (ZMod p) O) (s : Bool) (x y : Vertex p → ℤ) :
    full ψ s (x+y) = full ψ s x + full ψ s y := by
  simp only [full,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem full_smul (ψ : AddChar (ZMod p) O) (s : Bool) (n : ℤ) (x : Vertex p → ℤ) :
    full ψ s (n • x) = n • full ψ s x := by
  simp only [full,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem full_single (ψ : AddChar (ZMod p) O) (s : Bool) (g : Vertex p) :
    full ψ s (Pi.single g 1) = (↑(if s then (vertexUnit ψ g)⁻¹ else vertexUnit ψ g) : BlockOp p O) := by
  simp [full,Pi.single_apply,ite_smul]

end

end Heisenberg.AbelianPairing
