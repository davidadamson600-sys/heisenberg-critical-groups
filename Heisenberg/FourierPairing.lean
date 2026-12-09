import Heisenberg.Fourier

namespace Heisenberg.Fourier

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
/-- Symmetry of the one-coordinate character table for the bilinear dot product. -/
theorem synth_pair (ψ : AddChar (ZMod p) k) (a b : ZMod p → k) :
    (∑ x, synth ψ a x * b x) = ∑ u, a u * synth ψ b u := by
  simp only [synth, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm u x]
  ring

theorem parseval (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0) (a b : ZMod p → k) :
    (∑ x, synth ψ a x * synth ψ b x) = (p:k) * ∑ u, a u * b (-u) := by
  rw [synth_pair, Finset.mul_sum]
  simp_rw [synth_twice ψ hψ]
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- The two-coordinate transform scales the graph's coefficient pairing by p². -/
theorem graph_parseval (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0)
    (a b : ZMod p → ZMod p → ZMod p → k) :
    (∑ v : Vertex p, expand ψ a v * expand ψ b v) =
      (p:k)^2 * ∑ x, ∑ u, ∑ s, a u s x * b (-u) (-s) x := by
  simp only [Fintype.sum_prod_type, expand_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp_rw [parseval ψ hψ]
  rw [← Finset.mul_sum]
  rw [pow_two, mul_assoc (p:k) (p:k)]
  apply congrArg (fun v : k => (p:k)*v)
  rw [Finset.sum_comm]
  simp_rw [parseval ψ hψ]
  rw [Finset.mul_sum]

end Heisenberg.Fourier
