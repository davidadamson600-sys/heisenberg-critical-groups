import Heisenberg.RankSurjection
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

namespace Heisenberg.IntegralSplitting

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {L D U V : Type*} [AddCommGroup L] [AddCommGroup U] [Module (ZMod p) U]
  [AddCommGroup V] [Module (ZMod p) V]

omit [AddCommGroup L] in
/-- A surjective parametrization of both arguments preserves the cardinality
of the set of rows, even if the parameter set has no linear structure. -/
theorem card_rows (F : Form (ZMod p) V) (q : L → V) (hq : Function.Surjective q)
    (R : L → L → ZMod p) (h : ∀ x y, F (q x) (q y) = R x y) :
    Nat.card (Set.range R) = Nat.card (LinearMap.range F) := by
  let f : LinearMap.range F → Set.range R := fun r =>
    ⟨fun y => r.val (q y),by
      obtain ⟨z,hz⟩ := r.property
      obtain ⟨x,rfl⟩ := hq z
      exact ⟨x,funext fun y => by rw [←hz,h]⟩⟩
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    obtain ⟨y,rfl⟩ := hq v
    exact congrArg (fun z : Set.range R => z.val y) he
  have hs : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    exact ⟨⟨F (q x),⟨_,rfl⟩⟩,Subtype.ext (funext (h x))⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm

/-- Keep both the projection and the row of the integral pairing. This avoids
a choice of basis for the integral preimage of the top radical. -/
def joint (π : L →ₗ[ℤ] U) (R : L →ₗ[ℤ] (L → ZMod p)) :
    Submodule (ZMod p) (U × (L → ZMod p)) where
  carrier := Set.range (π.prod R)
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨x,rfl⟩
    refine ⟨c.val • x,?_⟩
    rw [map_nsmul,←Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val]

def imagePoint (π : L →ₗ[ℤ] U) (R : L →ₗ[ℤ] (L → ZMod p)) (x : L) : joint π R :=
  ⟨(π x,R x),x,rfl⟩

theorem onto (π : L →ₗ[ℤ] U) (R : L →ₗ[ℤ] (L → ZMod p)) :
    Function.Surjective (imagePoint π R) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

private theorem smul_of_add {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (f : V → W) (h : ∀ x y, f (x+y)=f x+f y) (a : ZMod p) (v : V) :
    f (a • v)=a • f v := by
  have ht := map_nsmul (AddMonoidHom.mk' f h) a.val v
  rw [←Nat.cast_smul_eq_nsmul (ZMod p),←Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_zmod_val] at ht
  exact ht

theorem descend (π : L →ₗ[ℤ] U) (R : L →ₗ[ℤ] (L → ZMod p)) (hs : ∀ x y, R x y=R y x) :
    ∃ F : Form (ZMod p) (joint π R), ∀ x y, F (imagePoint π R x) (imagePoint π R y)=R x y := by
  let q := imagePoint π R
  let r := Function.surjInv (onto π R)
  have hr (v : joint π R) : q (r v)=v := Function.surjInv_eq (onto π R) v
  let g (v w : joint π R) := v.val.2 (r w)
  have hg (x y : L) : g (q x) (q y)=R x y := by
    change R x (r (q y))=R x y
    rw [hs,hs x y]
    exact congrArg (fun v : joint π R => v.val.2 x) (hr (q y))
  have hg' (v w : joint π R) : g v w=g w v := by
    obtain ⟨x,rfl⟩ := onto π R v
    obtain ⟨y,rfl⟩ := onto π R w
    exact (hg x y).trans ((hs x y).trans (hg y x).symm)
  have ha (x y z : joint π R) : g (x+y) z=g x z+g y z := rfl
  have hb (x y z : joint π R) : g x (y+z)=g x y+g x z := by rw [hg',ha,hg' y,hg' z]
  exact ⟨LinearMap.mk₂ (ZMod p) g ha
    (fun a u v => smul_of_add (fun x => g x v) (fun x y => ha x y v) a u)
    hb (fun a u v => smul_of_add (g u) (hb u) a v),hg⟩

/-- An exact rank-addition statement for an integral graph lattice. It suffices
that the central representatives cover the kernel up to equality of rows. -/
theorem count [FiniteDimensional (ZMod p) U]
    (π : L →ₗ[ℤ] U) (hπ : Function.Surjective π)
    (R : L →ₗ[ℤ] (L → ZMod p)) (hs : ∀ x y, R x y=R y x)
    [Finite (LinearMap.range R)]
    (P : U ≃ₗ[ZMod p] (U →ₗ[ZMod p] ZMod p)) (hP : ∀ x y, P x y=P y x)
    (H : Submodule (ZMod p) U) (hco : ∀ u, (∀ v ∈ H, P u v=0) → u ∈ H)
    (hl : ∀ u ∈ H, ∃ x, π x=u ∧ ∀ y, R x y=P u (π y))
    (j : D → L) (hj : ∀ a, π (j a)=0)
    (hk : ∀ x, π x=0 → ∃ a, R (j a)=R x) :
    Nat.card (LinearMap.range R) = p ^ Module.finrank (ZMod p) U *
      Nat.card (Set.range (fun a b => R (j a) (j b))) := by
  let E := joint π R
  letI : Finite U := Finite.of_injective (Module.finBasis (ZMod p) U).equivFun
    (Module.finBasis (ZMod p) U).equivFun.injective
  let inclusion (v : E) : U × LinearMap.range R :=
    (v.val.1,⟨v.val.2,by obtain ⟨x,hx⟩ := v.property; exact ⟨x,congrArg Prod.snd hx⟩⟩)
  letI : Finite E := Finite.of_injective inclusion (by
    intro a b h
    have h₁ : a.val.1=b.val.1 := congrArg (fun z : U × LinearMap.range R => z.1) h
    have h₂ : a.val.2=b.val.2 := congrArg (fun z : U × LinearMap.range R => z.2.val) h
    exact Subtype.ext (Prod.ext h₁ h₂))
  letI : FiniteDimensional (ZMod p) E := Module.Finite.of_finite
  let q := imagePoint π R
  let pr := (LinearMap.fst (ZMod p) U (L → ZMod p)).comp E.subtype
  have ep (x : L) : pr (q x)=π x := rfl
  have hp : Function.Surjective pr := by
    intro u
    obtain ⟨x,rfl⟩ := hπ u
    exact ⟨q x,rfl⟩
  obtain ⟨F,he⟩ := descend π R hs
  have sym (v w : E) : F v w=F w v := by
    obtain ⟨x,rfl⟩ := onto π R v
    obtain ⟨y,rfl⟩ := onto π R w
    rw [he,he,hs]
  have lift (u) (hu : u ∈ H) : ∃ v, pr v=u ∧ ∀ w, F v w=P u (pr w) := by
    obtain ⟨x,hx,hy⟩ := hl u hu
    refine ⟨q x,hx,?_⟩
    intro w
    obtain ⟨y,rfl⟩ := onto π R w
    exact (he x y).trans (hy y)
  let W := LinearMap.ker pr
  let g (a : D) : W := ⟨q (j a),hj a⟩
  have hg : Function.Surjective g := by
    intro w
    obtain ⟨x,hx⟩ := onto π R w.val
    have hz : π x=0 := by rw [←ep,show q x=w.val from hx]; exact w.property
    obtain ⟨a,ha⟩ := hk x hz
    refine ⟨a,Subtype.ext ?_⟩
    rw [←hx]
    exact Subtype.ext (Prod.ext ((hj a).trans hz.symm) ha)
  have hdim := RankSurjection.rank_sum (W:=↥W) F sym P hP pr hp W.subtype
    (Submodule.range_subtype W).symm H hco lift
  have h₁ : Nat.card (LinearMap.range R) = Nat.card (LinearMap.range F) :=
    card_rows F q (onto π R) R he
  let S : Form (ZMod p) (↥W) := F.compl₁₂ W.subtype W.subtype
  have h₂ := card_rows (V:=↥W) S g hg
    (fun a b => R (j a) (j b)) (fun a b => he (j a) (j b))
  rw [h₁,h₂,Module.natCard_eq_pow_finrank (K:=ZMod p) (V:=↥(LinearMap.range F)),
    Module.natCard_eq_pow_finrank (K:=ZMod p) (V:=↥(LinearMap.range S)),hdim,pow_add,
    Nat.card_eq_fintype_card,ZMod.card]

end
end Heisenberg.IntegralSplitting
