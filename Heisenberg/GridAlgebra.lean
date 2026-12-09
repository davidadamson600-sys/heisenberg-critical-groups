import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Ring.Semiconj
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic

namespace Heisenberg.ScaledGrid

open Polynomial

set_option linter.unusedSectionVars false

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

def exponents (p : ℕ) [Fact p.Prime] : Fin p ≃ ZMod p where
  toFun j := j.val
  invFun i := ⟨i.val,i.val_lt⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv i := ZMod.natCast_zmod_val i

theorem exponents_val (j : Fin p) : (exponents p j).val = j.val :=
  ZMod.val_natCast_of_lt j.isLt

abbrev Mat (p : ℕ) (R : Type*) := Matrix (ZMod p) (ZMod p) R

/-- The truncated multiplication operator, over an arbitrary ring. -/
def truncW (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Mat p R :=
  fun i j => if i.val=j.val+1 then 1 else 0

def affine (h : R) : R[X] := C (1+h^2)*X+C h

/-- Coefficient action of the exact finite cyclic shift. -/
noncomputable def integralS (p : ℕ) [Fact p.Prime] (h : R) : Mat p R :=
  fun i j => (affine h ^ j.val).coeff i.val

theorem affine_degree (h : R) (j : ZMod p) : (affine h ^ j.val).natDegree < p := by
  have h₁ : (affine h).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    · simp
  have h₂ : (affine h ^ j.val).natDegree ≤ j.val * (affine h).natDegree := natDegree_pow_le
  exact (h₂.trans (by simpa using Nat.mul_le_mul_left j.val h₁ : _ ≤ j.val)).trans_lt j.val_lt

theorem integralS_map (p : ℕ) [Fact p.Prime] (h : R) (ρ : R →+* S) :
    (integralS p h).map ρ = integralS p (ρ h) := by
  ext i j
  rw [Matrix.map_apply,integralS,←coeff_map]
  simp [integralS,affine]

section Recipe

variable {A : Type*} [Ring A] [Algebra R A]

/-- The six generators in positive and negative directions, expressed without
matrix inversion, since M and S have p-th power one. -/
def recipe (p : ℕ) (a b : R) (M S : A) : A :=
  M + M^(p-1) + S + S^(p-1) + a • (M*S) + b • (S^(p-1)*M^(p-1)) - (6:R) • 1

private theorem scale_semiconj {V M N : A} (c : R) (h : SemiconjBy V M N) :
    SemiconjBy V (c • M) (c • N) := by
  rw [SemiconjBy,mul_smul_comm,smul_mul_assoc,h.eq]

theorem recipe_intertwine (p : ℕ) (a b : R) {V M S M' S' : A}
    (hM : SemiconjBy V M M') (hS : SemiconjBy V S S') :
    SemiconjBy V (recipe p a b M S) (recipe p a b M' S') := by
  have hm := hM.pow_right (p-1)
  have hs := hS.pow_right (p-1)
  have base := ((hM.add_right hm).add_right hS).add_right hs
  have pos := scale_semiconj a (hM.mul_right hS)
  have neg := scale_semiconj b (hs.mul_right hm)
  exact ((base.add_right pos).add_right neg).sub_right
    (scale_semiconj (6:R) (SemiconjBy.one_right V))

end Recipe

end

end Heisenberg.ScaledGrid
