import Heisenberg.Splitting
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Heisenberg.RankSurjection

variable {k A V U W : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  [AddCommGroup W] [Module k W]

/-- A surjective presentation does not change the rank of a bilinear form.
This compares images by an explicit isomorphism, allowing a presentation
with redundant coordinates. -/
theorem pullback_rank (F : Form k V) (e : A →ₗ[k] V) (he : Function.Surjective e) :
    Module.finrank k (LinearMap.range (F.compl₁₂ e e)) =
    Module.finrank k (LinearMap.range F) := by
  let G := F.compl₁₂ e e
  let L : LinearMap.range F →ₗ[k] LinearMap.range G :=
    { toFun := fun c => ⟨c.val.comp e,by
        obtain ⟨v,hv⟩ := c.property
        obtain ⟨a,rfl⟩ := he v
        exact ⟨a,by rw [←hv]; rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    intro c d h
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    obtain ⟨a,rfl⟩ := he v
    exact congrArg (fun u : LinearMap.range G => u.val a) h
  have hs : Function.Surjective L := by
    rintro ⟨_,a,rfl⟩
    exact ⟨⟨F (e a),⟨e a,rfl⟩⟩,rfl⟩
  exact (LinearEquiv.ofBijective L ⟨hi,hs⟩).finrank_eq.symm

/-- Pointwise existence of high-degree lifts suffices to construct a single
linear section that agrees with the prescribed comparison form on all of H. -/
theorem compatible_section (F : Form k V) (P : U ≃ₗ[k] (U →ₗ[k] k))
    (π : V →ₗ[k] U) (honto : Function.Surjective π) (H : Submodule k U)
    (hlift : ∀ u ∈ H, ∃ v : V, π v=u ∧ ∀ w, F v w=P u (π w)) :
    ∃ s : U →ₗ[k] V, (∀ u, π (s u)=u) ∧ ∀ u ∈ H, ∀ w, F (s u) w=P u (π w) := by
  let D := F - P.toLinearMap.compl₁₂ π π
  let T := LinearMap.ker D ⊓ H.comap π
  let j := (π.comp T.subtype).codRestrict H (fun v => v.property.2)
  have hj : Function.Surjective j := by
    intro u
    obtain ⟨v,hv,he⟩ := hlift u.val u.property
    have hvT : v ∈ T := by
      constructor
      · change F v - (P (π v)).comp π=0
        rw [hv]
        apply sub_eq_zero.mpr
        exact LinearMap.ext he
      · change π v ∈ H
        rw [hv]
        exact u.property
    exact ⟨⟨v,hvT⟩,Subtype.ext hv⟩
  obtain ⟨sH,hsH⟩ := j.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hj)
  obtain ⟨g,hg⟩ := (T.subtype.comp sH).exists_extend
  obtain ⟨s₀,h₀⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr honto)
  have h₀' (u : U) : π (s₀ u)=u := LinearMap.congr_fun h₀ u
  let s := g + s₀.comp (LinearMap.id - π.comp g)
  refine ⟨s,?_,?_⟩
  · intro u
    change π (g u+s₀ (u-π (g u)))=u
    rw [map_add,h₀']
    abel
  · intro u hu w
    let u' : H := ⟨u,hu⟩
    have hgu : g u=(sH u').val := LinearMap.congr_fun hg u'
    have hp : π (g u)=u := by
      rw [hgu]
      exact congrArg Subtype.val (LinearMap.congr_fun hsH u')
    have hd : g u ∈ LinearMap.ker D := hgu.symm ▸ (sH u').property.1
    have hF : F (g u)=(P (π (g u))).comp π := sub_eq_zero.mp hd
    change F (g u+s₀ (u-π (g u))) w=_
    rw [hp,sub_self,map_zero,add_zero,hF,hp]
    rfl

/-- A coordinate-free rank formula for a surjective graph projection.
The presenting map j may itself have a nontrivial kernel. -/
theorem rank_sum [FiniteDimensional k U] [FiniteDimensional k W]
    (F : Form k V) (hF : ∀ v w, F v w=F w v)
    (P : U ≃ₗ[k] (U →ₗ[k] k)) (hP : ∀ u v, P u v=P v u)
    (π : V →ₗ[k] U) (honto : Function.Surjective π)
    (j : W →ₗ[k] V) (hexact : LinearMap.ker π = LinearMap.range j)
    (H : Submodule k U) (hco : ∀ u, (∀ h ∈ H, P u h=0) → u ∈ H)
    (hlift : ∀ u ∈ H, ∃ v : V, π v=u ∧ ∀ w, F v w=P u (π w)) :
    Module.finrank k (LinearMap.range F) =
      Module.finrank k U + Module.finrank k (LinearMap.range (F.compl₁₂ j j)) := by
  obtain ⟨s,hs,hl⟩ := compatible_section F P π honto H hlift
  let e := s.coprod j
  have he : Function.Surjective e := by
    intro v
    have hv : v-s (π v) ∈ LinearMap.ker π := by
      change π (v-s (π v))=0
      rw [map_sub,hs,sub_self]
    rw [hexact] at hv
    obtain ⟨w,hw⟩ := hv
    refine ⟨(π v,w),?_⟩
    change s (π v)+j w=v
    rw [hw]
    abel
  have hp (x : U × W) : π (e x)=x.1 := by
    have h : j x.2 ∈ LinearMap.ker π := by rw [hexact]; exact ⟨_,rfl⟩
    change π (s x.1+j x.2)=_
    rw [map_add,hs,show π (j x.2)=0 from h,add_zero]
  let G := F.compl₁₂ e e
  have hagree (h : U) (hh : h ∈ H) (v : U × W) : G (h,0) v=P h v.1 := by
    change F (s h+j 0) (e v)=_
    rw [map_zero,add_zero,hl h hh,hp]
  have hvert : vertical G=F.compl₁₂ j j := by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    change F (s 0+j v) (s 0+j w)=F (j v) (j w)
    rw [map_zero,zero_add,zero_add]
  rw [←pullback_rank F e he]
  have h := coisotropic_rank_split G (fun x y => hF (e x) (e y)) P hP H hco hagree
  rw [hvert] at h
  exact h

end Heisenberg.RankSurjection
