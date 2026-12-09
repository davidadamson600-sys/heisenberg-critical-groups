import Heisenberg.NineteenResidue
import Heisenberg.Ladder

namespace Heisenberg.Nineteen

/-- The integer scaled inverse after reduction to the residue field. -/
def reducedGreen : Matrix (NonRoot 19) (NonRoot 19) (ZMod 19) :=
  (greenMatrix f).map (Int.castRingHom (ZMod 19))

private def features (i : NonRoot 19) : Fin 10 → ZMod 19 :=
  let u := leftCoord i.val
  let v := rightCoord i.val
  ![u,u^2,u^3,u^4,u^5,v,v^2,v^3,v^4,v^5]

private def coefficients (j : NonRoot 19) : Fin 10 → ZMod 19 :=
  let u := leftCoord j.val
  let v := rightCoord j.val
  ![-48*u^5-11*v,120*u^4,-160*u^3,120*u^2,-48*u,
    -48*v^5-11*u,120*v^4,-160*v^3,120*v^2,-48*v]

private def coordinates : Matrix (NonRoot 19) (Fin 10) (ZMod 19) := features
private def weights : Matrix (Fin 10) (NonRoot 19) (ZMod 19) := fun a b => coefficients b a

theorem reducedGreen_factor : reducedGreen = coordinates*weights := by
  ext i j
  simp only [reducedGreen, Matrix.map_apply, Int.coe_castRingHom, greenMatrix, Int.cast_sub,
    green_residue, Matrix.mul_apply]
  simp [coordinates,weights,features,coefficients,profile,leftCoord,rightCoord,origin,relative,
    Fin.sum_univ_succ]
  ring

private def point (i : Fin 10) : NonRoot 19 :=
  let xy : Fin 10 → ZMod 19 × ZMod 19 := ![(17,14),(15,9),(13,4),(11,18),(9,13),(3,5),(6,10),(9,15),(12,1),(15,6)]
  ⟨((xy i).1,(xy i).2,1), by intro h; exact one_ne_zero (congrArg (fun v : Vertex 19 => v.2.2) h)⟩

private def small : Matrix (Fin 10) (Fin 10) (ZMod 19) :=
  ![![3,1,11,17,5,8,16,5,13,2],
    ![1,2,10,7,1,16,13,10,7,4],
    ![11,10,2,16,1,5,10,15,1,6],
    ![17,7,16,14,16,13,7,1,14,8],
    ![5,1,1,16,2,2,4,6,8,10],
    ![8,16,5,13,2,3,1,11,17,5],
    ![16,13,10,7,4,1,2,10,7,1],
    ![5,10,15,1,6,11,10,2,16,1],
    ![13,7,1,14,8,17,7,16,14,16],
    ![2,4,6,8,10,5,1,1,16,2]]

private def inverseSmall : Matrix (Fin 10) (Fin 10) (ZMod 19) :=
  ![![13,8,17,2,15,1,17,2,18,4],
    ![8,1,16,17,16,17,4,15,2,11],
    ![17,16,1,8,18,2,15,4,17,8],
    ![2,17,8,13,2,18,2,17,1,15],
    ![15,16,18,2,6,4,11,8,15,16],
    ![1,17,2,18,4,13,8,17,2,15],
    ![17,4,15,2,11,8,1,16,17,16],
    ![2,15,4,17,8,17,16,1,8,18],
    ![18,2,17,1,15,2,17,8,13,2],
    ![4,11,8,15,16,15,16,18,2,6]]

private def selectRows : Matrix (Fin 10) (NonRoot 19) (ZMod 19) :=
  fun i v => if v = point i then 1 else 0

private theorem restriction : selectRows*reducedGreen*selectRows.transpose = small := by
  ext i j
  have hh : (selectRows*reducedGreen*selectRows.transpose) i j = reducedGreen (point i) (point j) := by
    simp [selectRows,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_ite_eq',Finset.sum_ite_eq]
  rw [hh,reducedGreen_factor]
  exact (by decide : ∀ i j : Fin 10, (coordinates*weights) (point i) (point j) = small i j) i j

private theorem small_injective : Function.Injective small.mulVecLin := by
  have cert : inverseSmall*small = 1 := by
    ext i j
    exact (by decide : ∀ i j : Fin 10, (inverseSmall*small) i j = (1 : Matrix _ _ (ZMod 19)) i j) i j
  intro x y he
  have hv := congrArg inverseSmall.mulVec he
  change inverseSmall.mulVec (small.mulVec x) = inverseSmall.mulVec (small.mulVec y) at hv
  simpa only [Matrix.mulVec_mulVec,cert,Matrix.one_mulVec] using hv

/-- The top inverse-Laplacian pairing in the exceptional case has rank ten. -/
theorem reducedGreen_rank : Module.finrank (ZMod 19) (LinearMap.range reducedGreen.mulVecLin) = 10 := by
  apply Nat.le_antisymm
  · have he : reducedGreen.mulVecLin = coordinates.mulVecLin.comp weights.mulVecLin := by
      rw [reducedGreen_factor]
      apply LinearMap.ext
      intro x
      exact (Matrix.mulVec_mulVec x coordinates weights).symm
    rw [he]
    have hs := Submodule.finrank_mono (LinearMap.range_comp_le_range weights.mulVecLin coordinates.mulVecLin)
    have hc := LinearMap.finrank_range_le coordinates.mulVecLin
    exact hs.trans (by simpa [Module.finrank_fintype_fun_eq_card] using hc)
  · have hi : Function.Injective ((selectRows.mulVecLin.comp reducedGreen.mulVecLin).comp
        selectRows.transpose.mulVecLin) := by
      intro x y he
      apply small_injective
      change selectRows.mulVec (reducedGreen.mulVec (selectRows.transpose.mulVec x)) =
        selectRows.mulVec (reducedGreen.mulVec (selectRows.transpose.mulVec y)) at he
      simpa only [Matrix.mulVec_mulVec,← Matrix.mul_assoc,restriction,Matrix.mulVecLin_apply] using he
    simpa using rank_from_minor reducedGreen.mulVecLin selectRows.transpose.mulVecLin selectRows.mulVecLin hi

end Heisenberg.Nineteen
