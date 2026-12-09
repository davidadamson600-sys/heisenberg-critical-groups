import Heisenberg.TraceNumerator
import Heisenberg.AbelianTrace
import Heisenberg.GraphMiddle
import Heisenberg.BlockWeights

namespace Heisenberg.CentralCharacter

open AbelianValuation AbelianPairing TreeProduct Symbol Fourier GraphPairings GraphRows InversePairing

variable {p : ℕ} [hp' : Fact p.Prime]
variable {K : Type*} [Field K] [CharZero K] {j : Order p →+* K} {ψ : AddChar (ZMod p) K}

/-- Exact identification of the nonlinear term with the sum of the conjugate
matrix traces. The sign change on the character index is a bijection. -/
theorem orbit (hp : 5≤p) (t : ZMod p) (hψ : ψ≠0) (h₁ : ψ 1 = j (root p)) (x y : Source p) :
    centralTerm hp t ψ hψ x y = traceQuotient j (rawN t x y) (δ t) := by
  let T := {s : ZMod p // s≠0}
  let neg : T ≃ T := ⟨fun a => ⟨-a.val,neg_ne_zero.mpr a.property⟩,
    fun a => ⟨-a.val,neg_ne_zero.mpr a.property⟩,fun _ => Subtype.ext (neg_neg _),
    fun _ => Subtype.ext (neg_neg _)⟩
  unfold centralTerm traceQuotient
  let F := fun (i u : ZMod p) (s : T) => raw ψ (castDiv K x) u s.val i *
    solveBlock hp t ψ hψ (-u) (-s.val) (neg_ne_zero.mpr s.property)
      (raw ψ (castDiv K y) (-u) (-s.val)) i
  have switch : (∑ i, ∑ u, ∑ s, F i u s) = ∑ s, ∑ i, ∑ u, F i u s := by
    calc
      _ = ∑ i, ∑ s, ∑ u, F i u s := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  change (∑ i, ∑ u, ∑ s, F i u s) = _
  rw [switch]
  apply Fintype.sum_equiv neg
  intro s
  have hc := central_orbit_trace hp t ψ hψ x y (-s.val) (neg_ne_zero.mpr s.property)
  rw [neg_neg] at hc
  exact hc.trans (trace_fraction (conjugate_map h₁ _ (neg s).property) t x y)

theorem central_numerator (t : ZMod p) (x y : Vertex p → ℤ) :
    rawN t (central x) (central y) =
      ((χ p (-1)-1)*(χ p 1-1)) *
        numerator t (full (χ p) false x) (full (χ p) true y) := by
  unfold rawN
  rw [←full_spread,←full_spread,spread_central,spread_central,full_diff,full_diff]
  exact numerator_scalar _ _ _ _ _

theorem diff_factor {R : Type*} [CommRing R] (ι : Order p →+* R) (h : R)
    (hr : ι (root p) = 1+h^2) :
    ι ((χ p (-1)-1)*(χ p 1-1)) = h^4 * (-ι (χ p (-1))) := by
  have he : ι (χ p (-1)) * (1+h^2) = 1 := by
    rw [←hr,←χ_one,←map_mul,←AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one,map_one]
  rw [map_mul,map_sub,map_sub,map_one,χ_one,hr]
  linear_combination h^2 * he

end Heisenberg.CentralCharacter
