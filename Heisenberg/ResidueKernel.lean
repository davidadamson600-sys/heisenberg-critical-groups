import Heisenberg.GreenLayer
import Heisenberg.GraphOrder
import Heisenberg.TorsionCounts
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace Heisenberg.ResidueKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem cast_action (p : ℕ) (A : Matrix ι ι ℤ) (v : ι → ℤ) :
    GreenLayer.reduce p (A.mulVecLin v) =
    (A.map (Int.castRingHom (ZMod p))).mulVecLin (GreenLayer.reduce p v) := by
  ext i
  simp [GreenLayer.reduce, Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]

omit [Fintype ι] [DecidableEq ι] in
private theorem red_zero (p : ℕ) (x : ι → ℤ) :
    GreenLayer.reduce p x = 0 ↔ ∃ y : ι → ℤ, x = p • y := by
  constructor
  · intro h
    have hd (i : ι) : (p:ℤ) ∣ x i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    choose y hy using hd
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    ext i
    simp [GreenLayer.reduce, nsmul_eq_mul]

/-- For an injective integral presentation A, the residue nullspace has exactly
as many elements as the subgroup killed by p in the integral cokernel. -/
noncomputable def firstEquiv (p : ℕ) (hp : p ≠ 0) (A : Matrix ι ι ℤ)
    (hinj : Function.Injective A.mulVecLin) :
    Killed p (MatrixCoker A) ≃ LinearMap.ker (A.map (Int.castRingHom (ZMod p))).mulVecLin := by
  let V := ι → ℤ
  let q := (LinearMap.range A.mulVecLin).mkQ
  let X := LinearMap.ker ((A.mulVecLin.comp (LinearMap.fst ℤ V V)) -
    p • (LinearMap.snd ℤ V V))
  have rel (x : X) : A.mulVecLin x.val.1 = p • x.val.2 := sub_eq_zero.mp x.property
  let f := q.comp ((LinearMap.snd ℤ V V).comp X.subtype)
  let g := (GreenLayer.reduce p).comp ((LinearMap.fst ℤ V V).comp X.subtype)
  have ker_eq : LinearMap.ker f = LinearMap.ker g := by
    ext x
    change q x.val.2 = 0 ↔ GreenLayer.reduce p x.val.1 = 0
    rw [red_zero,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,hinj (by rw [map_nsmul,hy,rel])⟩
    · rintro ⟨y,hy⟩
      refine ⟨y,?_⟩
      have h := rel x
      rw [hy,map_nsmul] at h
      exact funext fun i => mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp) (congrFun h i)
  let middle := f.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ ker_eq).trans g.quotKerEquivRange)
  have lf (z : MatrixCoker A) : z ∈ LinearMap.range f ↔ p • z = 0 := by
    constructor
    · rintro ⟨x,rfl⟩
      change p • q x.val.2 = 0
      rw [←map_nsmul,←rel]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x.val.1,rfl⟩
    · intro hz
      obtain ⟨w,rfl⟩ := (LinearMap.range A.mulVecLin).mkQ_surjective z
      obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
      exact ⟨⟨(v,w),sub_eq_zero.mpr hv⟩,rfl⟩
  have rg (z : ι → ZMod p) : z ∈ LinearMap.range g ↔
      z ∈ LinearMap.ker (A.map (Int.castRingHom (ZMod p))).mulVecLin := by
    constructor
    · rintro ⟨x,rfl⟩
      change (A.map (Int.castRingHom (ZMod p))).mulVecLin (GreenLayer.reduce p x.val.1) = 0
      rw [←cast_action,red_zero]
      exact ⟨x.val.2,rel x⟩
    · intro hz
      choose v hv using fun i => ZMod.intCast_surjective (z i)
      have he : GreenLayer.reduce p v = z := funext hv
      obtain ⟨w,hw⟩ := (red_zero p _).mp (by rw [cast_action,he]; exact hz :
        GreenLayer.reduce p (A.mulVecLin v) = 0)
      exact ⟨⟨(v,w),sub_eq_zero.mpr hw⟩,he⟩
  exact (Equiv.subtypeEquivRight (fun z => (lf z).symm)).trans
    (middle.toEquiv.trans (Equiv.subtypeEquivRight rg))

/-- The primary subgroup contains precisely the same elements killed by p. -/
def primaryKilled (p : ℕ) (G : Type*) [AddCommGroup G] :
    Killed p (pPrimary p G) ≃ Killed p G where
  toFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val,1,by simpa using x.property⟩,Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The residue nullspace of the actual reduced integer Laplacian counts the
first torsion kernel of the actual primary group for every prime and twist. -/
noncomputable def graphFirstEquiv {p : ℕ} [hp : Fact p.Prime] (h : 5 ≤ p) (t : ZMod p) :
    Killed p (Primary p t) ≃
    LinearMap.ker ((reducedLaplacian p t).map (Int.castRingHom (ZMod p))).mulVecLin :=
  (primaryKilled p _).trans (firstEquiv p hp.out.ne_zero _ (reduced_injective h t))

/-- The first torsion count needed by the classification is p to the actual
reduced Laplacian nullity over the residue field. -/
theorem first_count {p : ℕ} [hp : Fact p.Prime] (h : 5 ≤ p) (t : ZMod p) :
    Nat.card (Killed p (Primary p t)) =
    p^(Module.finrank (ZMod p)
      (LinearMap.ker ((reducedLaplacian p t).map (Int.castRingHom (ZMod p))).mulVecLin)) := by
  let N := LinearMap.ker ((reducedLaplacian p t).map (Int.castRingHom (ZMod p))).mulVecLin
  let e : N ≃ₗ[ZMod p] (Fin (Module.finrank (ZMod p) N) → ZMod p) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_fintype_fun_eq_card])
  rw [Nat.card_congr (graphFirstEquiv h t), Nat.card_congr e.toEquiv, Nat.card_fun]
  simp [N]

end Heisenberg.ResidueKernel
