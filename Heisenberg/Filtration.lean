import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

namespace Heisenberg

/-- The dimension bound used for the middle two stages in Section 6. -/
theorem orthogonal_rank_bound {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (F : V →ₗ[k] V →ₗ[k] k) (W H : Submodule k V)
    (horth : ∀ w ∈ W, ∀ h ∈ H, F w h = 0) :
    Module.finrank k (LinearMap.range F) ≤
      Module.finrank k (V ⧸ W) + Module.finrank k (V ⧸ H) := by
  let G := F.comp W.subtype
  have incl : LinearMap.range G ≤ H.dualAnnihilator := by
    rintro _ ⟨w,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (horth w.val w.property)
  have hr := Submodule.finrank_mono incl
  let j : LinearMap.ker G →ₗ[k] LinearMap.ker F :=
    (W.subtype.comp (LinearMap.ker G).subtype).codRestrict _ (fun w => w.property)
  have hj : Function.Injective j := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : LinearMap.ker F => x.val) hab
  have hk := LinearMap.finrank_le_finrank_of_injective hj
  have hf := F.finrank_range_add_finrank_ker
  have hg := G.finrank_range_add_finrank_ker
  have hw := W.finrank_quotient_add_finrank
  have hstep : Module.finrank k (LinearMap.range F) ≤
      Module.finrank k (V ⧸ W) + Module.finrank k (LinearMap.range G) := by omega
  rw [(Subspace.quotEquivAnnihilator H).finrank_eq]
  exact hstep.trans (Nat.add_le_add_left hr _)

/-- Dimension of the rank bound when the lower graded dimensions are at most i+1. -/
theorem middle_layer_count (l : ℕ) :
    2 * (∑ i ∈ Finset.range l, (i+1)) + (l+1) = (l+1)^2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ]
    nlinarith

end Heisenberg
