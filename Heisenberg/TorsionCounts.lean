import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement

namespace Heisenberg

abbrev Layers (p a b c : ℕ) :=
  (Fin a → ZMod p) × (Fin b → ZMod (p^2)) × (Fin c → ZMod (p^3))

abbrev Killed (n : ℕ) (G : Type*) [AddCommGroup G] := {x : G // n • x = 0}

def killedCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (n : ℕ) (e : A ≃+ B) :
    Killed n A ≃ Killed n B where
  toFun x := ⟨e x.val, by rw [← map_nsmul, x.property, map_zero]⟩
  invFun y := ⟨e.symm y.val, by rw [← map_nsmul, y.property, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)

def killedProd {A B : Type*} [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    Killed n (A × B) ≃ Killed n A × Killed n B where
  toFun x := (⟨x.val.1,congrArg Prod.fst x.property⟩, ⟨x.val.2,congrArg Prod.snd x.property⟩)
  invFun x := ⟨(x.1.val,x.2.val),Prod.ext x.1.property x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def killedFun (ι A : Type*) [AddCommGroup A] (n : ℕ) :
    Killed n (ι → A) ≃ (ι → Killed n A) where
  toFun x i := ⟨x.val i,congrFun x.property i⟩
  invFun x := ⟨fun i => (x i).val, funext fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem killed_mod_iff (a b : ℕ) [NeZero a] [NeZero b] (x : ZMod (a*b)) :
    a • x = 0 ↔ b ∣ x.val := by
  have he : ((a*x.val : ℕ) : ZMod (a*b)) = a • x := by simp [nsmul_eq_mul]
  rw [← he, ZMod.natCast_zmod_eq_zero_iff_dvd]
  exact Nat.mul_dvd_mul_iff_left (NeZero.pos a)

/-- The kernel of multiplication by a on ℤ/(a b) consists of the multiples of b. -/
def killedZMod (a b : ℕ) [NeZero a] [NeZero b] : Killed a (ZMod (a*b)) ≃ Fin a where
  toFun x := ⟨x.val.val/b, (Nat.div_lt_iff_lt_mul (NeZero.pos b)).mpr x.val.val_lt⟩
  invFun i := ⟨((i.val*b:ℕ):ZMod (a*b)), (killed_mod_iff a b _).mpr (by
    rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right i.isLt (NeZero.pos b))]
    exact dvd_mul_left _ _)⟩
  left_inv x := by
    apply Subtype.ext
    change (((x.val.val/b*b : ℕ)) : ZMod (a*b)) = x.val
    rw [Nat.div_mul_cancel ((killed_mod_iff a b x.val).mp x.property), ZMod.natCast_zmod_val]
  right_inv i := by
    apply Fin.ext
    change ((↑(i.val*b) : ZMod (a*b)).val)/b = i.val
    rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_right i.isLt (NeZero.pos b))]
    exact Nat.mul_div_cancel _ (NeZero.pos b)

theorem killed_zmod_card (p : ℕ) [NeZero p] (r j : ℕ) :
    Nat.card (Killed (p^r) (ZMod (p^j))) = p^(min r j) := by
  by_cases h : r ≤ j
  · have he : p^j = p^r*p^(j-r) := by rw [← pow_add, Nat.add_sub_of_le h]
    rw [min_eq_left h, he]
    exact (Nat.card_congr (killedZMod (p^r) (p^(j-r)))).trans (by simp)
  · have he : p^j ∣ p^r := pow_dvd_pow p (by omega)
    have hz (x : ZMod (p^j)) : p^r • x = 0 := by
      rw [nsmul_eq_mul, (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr he, zero_mul]
    let E : Killed (p^r) (ZMod (p^j)) ≃ ZMod (p^j) :=
      ⟨Subtype.val, fun x => ⟨x,hz x⟩, fun _ => rfl, fun _ => rfl⟩
    rw [min_eq_right (by omega),Nat.card_congr E,Nat.card_zmod]

theorem killed_layers_card (p : ℕ) [NeZero p] (r a b c : ℕ) :
    Nat.card (Killed (p^r) (Layers p a b c)) =
      p^(min r 1*a + min r 2*b + min r 3*c) := by
  have factor (j n : ℕ) :
      Nat.card (Killed (p^r) (Fin n → ZMod (p^j))) = p^(min r j*n) := by
    rw [Nat.card_congr (killedFun (Fin n) (ZMod (p^j)) (p^r)), Nat.card_fun, killed_zmod_card,
      pow_mul]
    simp
  have e₁ : Nat.card (Killed (p^r) (Fin a → ZMod p)) = p^(min r 1*a) := by
    let F (n : ℕ) := Nat.card (Killed (p^r) (Fin a → ZMod n))
    exact (congrArg F (pow_one p).symm).trans (factor 1 a)
  unfold Layers
  rw [Nat.card_congr (killedProd (p^r)), Nat.card_prod, e₁,
    Nat.card_congr (killedProd (p^r)), Nat.card_prod, factor, factor]
  simp [pow_add,mul_assoc]

end Heisenberg
