import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Heisenberg

section Splitting

variable {k U W : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]

abbrev Form (k V : Type*) [Field k] [AddCommGroup V] [Module k V] := V →ₗ[k] V →ₗ[k] k

def vertical (F : Form k (U × W)) : Form k W :=
  F.compl₁₂ (LinearMap.inr k U W) (LinearMap.inr k U W)

/-- Rank addition in Section 7, using coordinates from any linear section of the
surjection. The coisotropic assumption is the inclusion of the orthogonal space in H. -/
theorem coisotropic_rank_split [FiniteDimensional k U] [FiniteDimensional k W]
    (F : Form k (U × W)) (hF : ∀ x y, F x y = F y x)
    (P : U ≃ₗ[k] (U →ₗ[k] k)) (hP : ∀ x y, P x y = P y x)
    (H : Submodule k U)
    (hco : ∀ x, (∀ h ∈ H, P x h = 0) → x ∈ H)
    (hagree : ∀ h ∈ H, ∀ v : U × W, F (h,0) v = P h v.1) :
    Module.finrank k (LinearMap.range F) =
      Module.finrank k U + Module.finrank k (LinearMap.range (vertical F)) := by
  let C := vertical F
  let B : W →ₗ[k] (U →ₗ[k] k) :=
    F.compl₁₂ (LinearMap.inr k U W) (LinearMap.inl k U W)
  let d : W →ₗ[k] U := P.symm.toLinearMap.comp B
  have rep (w : W) (u : U) : P (d w) u = F (0,w) (u,0) := by
    change P (P.symm (B w)) u = _
    rw [P.apply_symm_apply]
    rfl
  have hd (w : W) : d w ∈ H := by
    apply hco
    intro h hh
    rw [rep, hF, hagree h hh]
    exact map_zero _
  have section_nonnull (u : U) (hu : ∀ x : U, F (u,0) (x,0) = 0) : u = 0 := by
    have mem : u ∈ H := by
      apply hco
      intro h hh
      rw [hP, ← hagree h hh (u,0), hF]
      exact hu h
    apply P.injective
    rw [map_zero]
    ext x
    exact (hagree u mem (x,0)).symm.trans (hu x)
  have eval (w : W) (v : U × W) : F (-d w,w) v = C w v.2 := by
    have h₁ : ((-d w,0) : U × W) + (0,w) = (-d w,w) := by simp
    have h₂ : ((v.1,0) : U × W) + (0,v.2) = v := by simp
    have hsumm : F (0,w) v = F (0,w) (v.1,0) + F (0,w) (0,v.2) := by
      simpa only [h₂] using (F (0,w)).map_add (v.1,0) (0,v.2)
    rw [← h₁, map_add, LinearMap.add_apply, hagree _ (H.neg_mem (hd w)), map_neg,
      LinearMap.neg_apply, rep, hsumm]
    change -F (0,w) (v.1,0) + (F (0,w) (v.1,0) + C w v.2) = C w v.2
    abel
  have decomp (u : U) (w : W) (v : U × W) :
      F (u,w) v = F (u+d w,0) v + C w v.2 := by
    have hs : ((u+d w,0) : U × W) + (-d w,w) = (u,w) := by simp
    conv_lhs => rw [← hs, map_add, LinearMap.add_apply, eval]
  have rad (u : U) (w : W) :
      (u,w) ∈ LinearMap.ker F ↔ u = -d w ∧ w ∈ LinearMap.ker C := by
    constructor
    · intro hz
      have hz' : F (u,w) = 0 := hz
      have hu : u + d w = 0 := by
        apply section_nonnull
        intro x
        have h := decomp u w (x,0)
        simpa [hz'] using h.symm
      have hu' : u = -d w := eq_neg_of_add_eq_zero_left hu
      refine ⟨hu', ?_⟩
      change C w = 0
      ext y
      have h := decomp u w (0,y)
      simpa [hz', hu] using h.symm
    · rintro ⟨rfl,hw⟩
      change C w = 0 at hw
      change F (-d w,w) = 0
      apply LinearMap.ext
      intro z
      change F (-d w,w) z = 0
      rw [eval, hw]
      rfl
  let E : LinearMap.ker F ≃ₗ[k] LinearMap.ker C :=
    { toFun := fun v => ⟨v.val.2, ((rad v.val.1 v.val.2).mp v.property).2⟩
      invFun := fun w => ⟨(-d w.val,w.val), (rad _ _).mpr ⟨rfl,w.property⟩⟩
      left_inv := by
        intro v
        apply Subtype.ext
        exact Prod.ext (((rad _ _).mp v.property).1.symm) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h₁ := F.finrank_range_add_finrank_ker
  have h₂ := C.finrank_range_add_finrank_ker
  have h₃ := E.finrank_eq
  rw [Module.finrank_prod] at h₁
  change Module.finrank k (LinearMap.range F) =
    Module.finrank k U + Module.finrank k (LinearMap.range C)
  omega

end Splitting
end Heisenberg
