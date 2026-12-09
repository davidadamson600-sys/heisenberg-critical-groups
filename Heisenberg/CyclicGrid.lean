import Heisenberg.GridAlgebra

/-!
# A cyclic-vector proof of the change of polynomial coordinate

The relations Q^p=0, BQ=((1+h²)Q+h)B, and B e₀=e₀ determine the actions on
the cyclic basis Q^j e₀. These identities are valid over coefficient rings
with nilpotents, including the truncated integral rings.
-/

namespace Heisenberg.ScaledGrid

open Polynomial

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

def truncD (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Mat p R :=
  fun i j => if j.val=i.val+1 then (j.val:R) else 0

private theorem successor (j : ZMod p) (hj : j.val+1 < p) : (j+1).val = j.val+1 := by
  rw [ZMod.val_add,ZMod.val_one'' hp.out.ne_one,Nat.mod_eq_of_lt hj]

private theorem predecessor (j : ZMod p) (hj : j.val ≠ 0) : (j-1).val+1 = j.val := by
  have hb : j.val-1 < p := lt_of_le_of_lt (Nat.sub_le _ _) j.val_lt
  have ha : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj
  have e := ZMod.val_natCast_of_lt hb
  rw [Nat.cast_sub ha,Nat.cast_one,ZMod.natCast_zmod_val] at e
  rw [e,Nat.sub_add_cancel ha]

theorem right_W (A : Mat p R) (i j : ZMod p) :
    (A * truncW p R) i j = if j.val+1 < p then A i (j+1) else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j.val+1 < p
  · have he := successor j h
    rw [if_pos h,Finset.sum_eq_single (j+1)]
    · simp [truncW,he]
    · intro a _ ha
      have hn : a.val ≠ j.val+1 := fun e => ha (ZMod.val_injective p (e.trans he.symm))
      simp [truncW,hn]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hn : a.val ≠ j.val+1 := fun e => h (e ▸ a.val_lt)
    simp [truncW,hn]

theorem right_D (A : Mat p R) (i j : ZMod p) :
    (A * truncD p R) i j = if j.val=0 then 0 else A i (j-1) * j.val := by
  rw [Matrix.mul_apply]
  by_cases h : j.val=0
  · simp [truncD,h]
  · have he := predecessor j h
    rw [if_neg h,Finset.sum_eq_single (j-1)]
    · simp [truncD,he]
    · intro a _ ha
      have hn : j.val ≠ a.val+1 := fun e =>
        ha (ZMod.val_injective p (Nat.add_right_cancel (e.symm.trans he.symm)))
      simp [truncD,hn]
    · simp

theorem truncW_pow (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] (n : ℕ)
    (i j : ZMod p) : ((truncW p R)^n) i j = if i.val=j.val+n then 1 else 0 := by
  induction n generalizing i j with
  | zero => simp [Matrix.one_apply,(ZMod.val_injective p).eq_iff]
  | succ n ih =>
    rw [pow_succ,right_W]
    by_cases h : j.val+1 < p
    · rw [if_pos h,ih,successor j h,show j.val+1+n=j.val+(n+1) by omega]
    · have hi := i.val_lt
      rw [if_neg h,if_neg (by omega)]

theorem truncW_nilpotent (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    (truncW p R)^p = 0 := by
  ext i j
  have hi := i.val_lt
  rw [truncW_pow,if_neg (by omega),Matrix.zero_apply]

/-- The commutator holds over every ring killing p, with the top row included. -/
theorem trunc_commutator (p : ℕ) [Fact p.Prime] (hc : (p:R)=0) :
    truncD p R * truncW p R - truncW p R * truncD p R = 1 := by
  ext i j
  rw [Matrix.sub_apply,right_W,right_D,Matrix.one_apply]
  have e₁ : (if j.val+1 < p then truncD p R i (j+1) else 0) =
      if i=j then (j.val:R)+1 else 0 := by
    by_cases h : j.val+1 < p
    · rw [if_pos h,truncD,successor j h,Nat.cast_add,Nat.cast_one]
      simp [(ZMod.val_injective p).eq_iff,eq_comm]
    · have hj := j.val_lt
      have hz : (j.val:R)+1 = 0 := by rw [←Nat.cast_succ,show j.val.succ=p by omega,hc]
      rw [if_neg h,hz,ite_self]
  have e₂ : (if j.val=0 then 0 else truncW p R i (j-1) * j.val) =
      if i=j then (j.val:R) else 0 := by
    by_cases hj : j.val=0
    · simp [hj]
    · rw [if_neg hj,truncW,predecessor j hj]
      simp [(ZMod.val_injective p).eq_iff,ite_mul]
  rw [e₁,e₂]
  by_cases he : i=j <;> simp [he]

/-- Columns obtained by applying powers of an operator to the constant vector. -/
def cyclic (Q : Mat p R) : Mat p R := fun i j => (Q^j.val) i 0

theorem cyclic_map (Q : Mat p R) (ρ : R →+* S) :
    (cyclic Q).map ρ = cyclic (Q.map ρ) := by
  ext i j
  exact congrArg (fun M : Mat p S => M i 0) (map_pow (RingHom.mapMatrix (m:=ZMod p) ρ) Q j.val)

theorem cyclic_W (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    cyclic (truncW p R) = 1 := by
  ext i j
  simp [cyclic,truncW_pow,Matrix.one_apply,(ZMod.val_injective p).eq_iff]

theorem cyclic_intertwine_W (Q : Mat p R) (hq : Q^p=0) :
    SemiconjBy (cyclic Q) (truncW p R) Q := by
  unfold SemiconjBy
  ext i j
  rw [right_W]
  change (if j.val+1 < p then (Q^(j+1).val) i 0 else 0) = (Q * Q^j.val) i 0
  rw [←pow_succ']
  by_cases h : j.val+1<p
  · rw [if_pos h,successor j h]
  · have hj := j.val_lt
    rw [if_neg h,show j.val+1=p by omega,hq,Matrix.zero_apply]

/-- On the cyclic basis, the j-th column of the affine substitution is the
operator polynomial ((1+h²)Q+h)^j applied to e₀. -/
theorem cyclic_affine (h : R) (Q : Mat p R) (i j : ZMod p) :
    (cyclic Q * integralS p h) i j =
      (((1+h^2) • Q + h • (1:Mat p R))^j.val) i 0 := by
  let f := affine h ^ j.val
  have en : aeval Q f = ((1+h^2) • Q + h • (1:Mat p R))^j.val := by
    rw [show f=affine h ^ j.val from rfl,affine,map_pow,map_add,map_mul,aeval_C,aeval_X,aeval_C,
      Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
  rw [←en,aeval_eq_sum_range' (affine_degree h j),←Fin.sum_univ_eq_sum_range,
    Matrix.sum_apply,Matrix.mul_apply]
  rw [←(exponents p).sum_comp (fun l => cyclic Q i l * integralS p h l j)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [cyclic,integralS,exponents_val,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem cyclic_intertwine_S (h : R) (B Q : Mat p R)
    (hcomm : B * Q = ((1+h^2) • Q + h • (1:Mat p R)) * B)
    (hzero : ∀ i, B i 0 = if i=0 then 1 else 0) :
    SemiconjBy (cyclic Q) (integralS p h) B := by
  let A := (1+h^2) • Q + h • (1:Mat p R)
  have e : SemiconjBy B Q A := hcomm
  unfold SemiconjBy
  ext i j
  rw [cyclic_affine]
  change (A^j.val) i 0 = (B * Q^j.val) i 0
  rw [(e.pow_right j.val).eq,Matrix.mul_apply]
  simp [hzero]

theorem cyclic_intertwine_recipe (h a b : R) (B Q : Mat p R) (hq : Q^p=0)
    (hcomm : B * Q = ((1+h^2) • Q + h • (1:Mat p R)) * B)
    (hzero : ∀ i, B i 0 = if i=0 then 1 else 0) :
    SemiconjBy (cyclic Q)
      (recipe p a b (1+h • truncW p R) (integralS p h)) (recipe p a b (1+h • Q) B) := by
  have hs : SemiconjBy (cyclic Q) (h • truncW p R) (h • Q) := by
    rw [SemiconjBy,Matrix.mul_smul,Matrix.smul_mul,(cyclic_intertwine_W Q hq).eq]
  exact recipe_intertwine p a b ((SemiconjBy.one_right _).add_right hs)
    (cyclic_intertwine_S h B Q hcomm hzero)

end Heisenberg.ScaledGrid
