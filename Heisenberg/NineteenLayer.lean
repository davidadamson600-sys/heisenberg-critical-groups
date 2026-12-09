import Heisenberg.Nineteen
import Heisenberg.NineteenTop
import Heisenberg.GreenLayer

namespace Heisenberg.Nineteen

/-- The image of multiplication by 19² inside the actual primary critical group. -/
abbrev lastLayer (t : ZMod 19) :=
  LinearMap.range ((19^2 : ℕ) • (LinearMap.id : Primary 19 t →ₗ[ℤ] Primary 19 t))

private abbrev A := reducedLaplacian 19 (4 : ZMod 19)
private abbrev B := greenMatrix f
private abbrev q := (LinearMap.range A.mulVecLin).mkQ
private abbrev n := 19^2*denominator

private theorem green_product : A*B = (19^3*denominator) • 1 :=
  green_identity (by decide) _ f denominator (19^3) green_equation

private theorem denom_inverse (y : Primary 19 (4 : ZMod 19)) :
    denominator • ((6177:ℕ) • y) = y := by
  have h : (19^3:ℕ) • y = 0 := AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp
    (dvd_of_eq exponent_four) y
  rw [← mul_smul, show denominator*6177 = 1+((denominator*6177-1)/6859)*19^3 by decide,
    add_smul, one_smul, mul_smul, h, smul_zero, add_zero]

private def fromPrimary : lastLayer 4 →+ LinearMap.range (n • q) where
  toFun x := ⟨x.val.val, by
    obtain ⟨y,hy⟩ := x.property
    change (19^2:ℕ) • y = x.val at hy
    obtain ⟨a,ha⟩ := (LinearMap.range A.mulVecLin).mkQ_surjective ((6177:ℕ) • y.val)
    refine ⟨a,?_⟩
    change (19^2*denominator:ℕ) • q a = x.val.val
    rw [ha, mul_smul]
    exact (congrArg (fun u : Primary 19 (4:ZMod 19) => (19^2:ℕ) • u.val) (denom_inverse y)).trans
      (congrArg Subtype.val hy)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem fromPrimary_bijective : Function.Bijective fromPrimary := by
  constructor
  · intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : LinearMap.range (n • q) => z.val) he
  · rintro ⟨x,⟨a,ha⟩⟩
    let y := denominator • q a
    have hy : y ∈ pPrimary 19 (CriticalGroup 19 (4:ZMod 19)) := by
      refine ⟨3, ?_⟩
      change (19^3:ℕ) • (denominator • q a) = 0
      rw [← mul_smul]
      exact (coker_annihilator_iff A _).mpr ⟨B,green_product⟩ _
    let w : Primary 19 (4:ZMod 19) := ⟨y,hy⟩
    refine ⟨⟨(19^2:ℕ) • w, ⟨w,rfl⟩⟩,Subtype.ext ?_⟩
    change (19^2:ℕ) • (denominator • q a) = x
    rw [← mul_smul]
    exact ha

private theorem reduce_action (a : NonRoot 19 → ℤ) :
    GreenLayer.reduce 19 (B.mulVecLin a) = reducedGreen.mulVecLin (GreenLayer.reduce 19 a) := by
  ext i
  simp [reducedGreen,GreenLayer.reduce,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]

private theorem reduced_image : LinearMap.range ((GreenLayer.reduce 19).comp B.mulVecLin) =
    (LinearMap.range reducedGreen.mulVecLin).restrictScalars ℤ := by
  ext v
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨GreenLayer.reduce 19 a, (reduce_action a).symm⟩
  · rintro ⟨a,rfl⟩
    choose z hz using fun i => ZMod.intCast_surjective (a i)
    refine ⟨z,?_⟩
    change GreenLayer.reduce 19 (B.mulVecLin z) = _
    rw [reduce_action]
    exact congrArg reducedGreen.mulVecLin (funext hz)

private noncomputable def layerFour : lastLayer 4 ≃+ (Fin 10 → ZMod 19) := by
  let first := AddEquiv.ofBijective fromPrimary fromPrimary_bijective
  have hi := injective_of_certificate A B (reduced_symm (4:ZMod 19)) _
    (by decide : 19^3*denominator ≠ 0) green_product
  let second := GreenLayer.layerEquiv A B 19 n (by decide) (by decide) hi
    (show A*B=(19*n) • 1 by simpa only [n,← Nat.mul_assoc] using green_product)
  let third := LinearEquiv.ofEq _ _ reduced_image
  let fourth : LinearMap.range reducedGreen.mulVecLin ≃ₗ[ZMod 19] (Fin 10 → ZMod 19) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [reducedGreen_rank,Module.finrank_fintype_fun_eq_card])
  exact ((first.trans second.toAddEquiv).trans third.toAddEquiv).trans fourth.toAddEquiv

private def layerCongr {s t : ZMod 19} (e : Primary 19 s ≃+ Primary 19 t) :
    lastLayer s ≃+ lastLayer t where
  toFun x := ⟨e x.val, by
    obtain ⟨v,hv⟩ := x.property
    exact ⟨e v,(map_nsmul e _ _).symm.trans (congrArg e hv)⟩⟩
  invFun x := ⟨e.symm x.val, by
    obtain ⟨v,hv⟩ := x.property
    exact ⟨e.symm v,(map_nsmul e.symm _ _).symm.trans (congrArg e.symm hv)⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)

/-- At either exceptional twist, the final nonzero primary layer is an elementary
abelian group of rank ten. Together with the exponent this identifies m₃. -/
noncomputable def exceptionalLastLayer (t : ZMod 19) (h : Exceptional t) :
    lastLayer t ≃+ (Fin 10 → ZMod 19) := by
  by_cases h4 : t=4
  · subst t; exact layerFour
  · have h16 := ((exceptional_19 t).mp h).resolve_left h4
    subst t
    exact (layerCongr (primaryTwistEquiv 19 16)).trans layerFour

theorem exceptional_last_card (t : ZMod 19) (h : Exceptional t) : Nat.card (lastLayer t) = 19^10 := by
  rw [Nat.card_congr (exceptionalLastLayer t h).toEquiv, Nat.card_eq_fintype_card]
  simp

end Heisenberg.Nineteen
