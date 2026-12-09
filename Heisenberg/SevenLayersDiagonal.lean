import Heisenberg.SevenLayersSmith
import Heisenberg.TorsionCounts
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Isomorphisms

namespace Heisenberg.Seven.Layers

set_option maxRecDepth 20000
set_option maxHeartbeats 500000

private abbrev J (c : Cert) := Fin c.units ⊕ (Fin c.sevens ⊕ (Fin c.squares ⊕ Fin 10))
private def size (c : Cert) : J c → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 7
  | .inr (.inr (.inl _)) => 49
  | .inr (.inr (.inr _)) => 343

private def slots (c : Cert) (h : c.units+c.sevens+c.squares+10=342) : J c ≃ I :=
  let lower : Fin c.sevens ⊕ (Fin c.squares ⊕ Fin 10) ≃ Fin (c.sevens+(c.squares+10)) :=
    ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv
  (((Equiv.refl _).sumCongr lower).trans finSumFinEquiv).trans (finCongr (by omega))

private def ix (c : Cert) : J c → ℕ
  | .inl i => i.val
  | .inr (.inl i) => c.units+i.val
  | .inr (.inr (.inl i)) => c.units+(c.sevens+i.val)
  | .inr (.inr (.inr i)) => c.units+(c.sevens+(c.squares+i.val))

private theorem slots_val (c : Cert) (h : c.units+c.sevens+c.squares+10=342) (j : J c) :
    (slots c h j).val = ix c j := by
  rcases j with _|_|_|_ <;> rfl

private theorem size_dvd (c : Cert) (j : J c) : size c j ∣ 343 := by
  rcases j with _|_|_|_ <;> simp only [size] <;> decide

private theorem slot_diagonal (c : Cert) (h : c.units+c.sevens+c.squares+10=342) (j : J c) :
    (diag c (slots c h j) : S) = (size c j : S) := by
  unfold diag
  rw [slots_val]
  rcases j with i|i|i|i
  all_goals have hi := i.isLt
  all_goals simp only [ix,size]; split_ifs <;> first | rfl | omega

private abbrev Coordinate (c : Cert) := (j : J c) → ZMod (size c j)

private def packEquiv (c : Cert) : Coordinate c ≃+ Heisenberg.Layers 7 c.sevens c.squares 10 where
  toFun f := (fun i => f (.inr (.inl i)), fun i => f (.inr (.inr (.inl i))),
             fun i => f (.inr (.inr (.inr i))))
  invFun v := fun
    | .inl _ => 0
    | .inr (.inl i) => v.1 i
    | .inr (.inr (.inl i)) => v.2.1 i
    | .inr (.inr (.inr i)) => v.2.2 i
  left_inv x := by funext j; rcases j with _|_|_|_ <;> first | rfl | exact @Subsingleton.elim (ZMod 1) _ _ _
  right_inv _ := rfl
  map_add' _ _ := rfl

private def project (c : Cert) (h : c.units+c.sevens+c.squares+10=342) :
    (I → S) →+ Coordinate c where
  toFun x j := ZMod.castHom (size_dvd c j) (ZMod (size c j)) (x (slots c h j))
  map_zero' := by funext j; exact map_zero _
  map_add' x y := by funext j; exact map_add _ _ _

private theorem onto (c : Cert) (h : c.units+c.sevens+c.squares+10=342) :
    Function.Surjective (project c h) := by
  intro a
  choose lifts hl using fun j => ZMod.intCast_surjective (a j)
  refine ⟨fun i => ((lifts ((slots c h).symm i) : ℤ) : S),?_⟩
  funext j
  change ZMod.castHom (size_dvd c j) (ZMod (size c j)) ((lifts ((slots c h).symm (slots c h j)) : ℤ) : S) = a j
  rw [(slots c h).symm_apply_apply]
  exact (map_intCast (ZMod.castHom (size_dvd c j) (ZMod (size c j))) (lifts j)).trans (hl j)

private theorem projection_kernel (c : Cert) (h : c.units+c.sevens+c.squares+10=342) :
    (LinearMap.range (D c).mulVecLin).restrictScalars ℤ = LinearMap.ker (project c h).toIntLinearMap := by
  ext a
  constructor
  · rintro ⟨v,rfl⟩
    change project c h ((D c).mulVecLin v) = 0
    funext j
    change ZMod.castHom (size_dvd c j) (ZMod (size c j)) ((D c).mulVec v (slots c h j)) = 0
    rw [show D c = Matrix.diagonal (fun i => (diag c i : S)) from rfl,Matrix.mulVec_diagonal,
      slot_diagonal, map_mul,map_natCast, ZMod.natCast_self, zero_mul]
  · intro ha
    have zeroj (j : J c) : ZMod.castHom (size_dvd c j) (ZMod (size c j)) (a (slots c h j))=0 :=
      congrFun (show project c h a = 0 from ha) j
    have divides (j : J c) : size c j ∣ (a (slots c h j)).val := by
      apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
      have z := congrArg (ZMod.castHom (size_dvd c j) (ZMod (size c j))) (ZMod.natCast_zmod_val (a (slots c h j)))
      rw [map_natCast] at z
      exact z.trans (zeroj j)
    choose w hw using divides
    refine ⟨fun i => (w ((slots c h).symm i) : S),?_⟩
    funext i
    obtain ⟨j,rfl⟩ := (slots c h).surjective i
    change ((D c).mulVec (fun i => (w ((slots c h).symm i) : S))) (slots c h j) = a (slots c h j)
    rw [show D c = Matrix.diagonal (fun i => (diag c i : S)) from rfl,Matrix.mulVec_diagonal,
      slot_diagonal,(slots c h).symm_apply_apply]
    exact (by simpa using congrArg (fun n : ℕ => (n:S)) (hw j).symm)

noncomputable def diagonalEquiv (c : Cert) (h : c.units+c.sevens+c.squares+10=342) :
    ModCoker (D c) ≃+ Heisenberg.Layers 7 c.sevens c.squares 10 :=
  ((Submodule.quotEquivOfEq _ _ (projection_kernel c h)).toAddEquiv.trans
    ((project c h).toIntLinearMap.quotKerEquivOfSurjective (onto c h)).toAddEquiv).trans (packEquiv c)

end Heisenberg.Seven.Layers
