import Heisenberg.Primary
import Heisenberg.Graph

namespace Heisenberg

def reflectNonRoot (p : ℕ) : NonRoot p ≃ NonRoot p := by
  let f : NonRoot p → NonRoot p := fun v =>
    ⟨reflect v.val, fun h => v.property (by simpa using congrArg reflect h)⟩
  exact { toFun := f, invFun := f,
          left_inv := fun x => Subtype.ext (reflect_involution x.val),
          right_inv := fun x => Subtype.ext (reflect_involution x.val) }

theorem reduced_reflect (p : ℕ) [Fact p.Prime] (t : ZMod p) (v w : NonRoot p) :
    reducedLaplacian p (1-t) (reflectNonRoot p v) (reflectNonRoot p w) =
      reducedLaplacian p t v w := by
  have hadj := (graphTwistIso p t).map_rel_iff (a := v.val) (b := w.val)
  change (graph p (1-t)).Adj (reflect v.val) (reflect w.val) ↔ (graph p t).Adj v.val w.val at hadj
  have heq : reflect v.val = reflect w.val ↔ v.val = w.val :=
    (Function.LeftInverse.injective (@reflect_involution p)).eq_iff
  change (if reflect v.val = reflect w.val then (6 : ℤ) else 0) -
      (if (graph p (1-t)).Adj (reflect v.val) (reflect w.val) then 1 else 0) = _
  simp only [heq, hadj]
  rfl

/-- Conjugating the integer matrix by the root-preserving vertex permutation
induces an isomorphism on its integral cokernel. -/
noncomputable def criticalTwistEquiv (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    CriticalGroup p t ≃ₗ[ℤ] CriticalGroup p (1-t) := by
  let e := reflectNonRoot p
  have hmat : Matrix.reindex e e (reducedLaplacian p t) = reducedLaplacian p (1-t) := by
    ext v w
    obtain ⟨v,rfl⟩ := e.surjective v
    obtain ⟨w,rfl⟩ := e.surjective w
    simpa [Matrix.reindex_apply] using (reduced_reflect p t v w).symm
  refine Submodule.Quotient.equiv _ _ (LinearEquiv.funCongrLeft ℤ ℤ e.symm) ?_
  rw [← hmat, Matrix.mulVecLin_reindex, LinearMap.range_comp, LinearEquiv.range_comp]
  rfl

/-- The symmetry holds on the actual p-primary groups. -/
noncomputable def primaryTwistEquiv (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    Primary p t ≃+ Primary p (1-t) := by
  let e := (criticalTwistEquiv p t).toAddEquiv
  let f {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (a : G ≃+ G')
      (x : pPrimary p G) : pPrimary p G' :=
    ⟨a x.val, by
      obtain ⟨n,hn⟩ := x.property
      exact ⟨n, by rw [← map_nsmul a, hn, map_zero]⟩⟩
  exact
    { toFun := f e, invFun := f e.symm
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val)
      map_add' := fun x y => Subtype.ext (e.map_add x.val y.val) }

end Heisenberg
