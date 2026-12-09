import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Lemmas

namespace Heisenberg.NineteenTransfer

noncomputable section

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

abbrev D := AddMonoidAlgebra (ZMod 19) (ZMod 19)

/-- The central translation by one, in the cyclic group algebra. -/
def r : D := AddMonoidAlgebra.single 1 1

/-- Reversing the index makes a positive translation of a function correspond
to multiplication by the positive generator of the cyclic group algebra. -/
def θ : (ZMod 19 → ZMod 19) ≃+ D where
  toFun u := Finsupp.equivFunOnFinite.symm (fun z => u (-z))
  invFun x z := x (-z)
  left_inv u := funext fun z => show u (- -z) = u z by rw [neg_neg]
  right_inv x := AddMonoidAlgebra.ext fun z => show x (- -z) = x z by rw [neg_neg]
  map_add' _ _ := AddMonoidAlgebra.ext fun _ => rfl

theorem coeff_theta (u : ZMod 19 → ZMod 19) (z : ZMod 19) : θ u z = u (-z) := rfl

theorem coeff_shift (x : D) (a z : ZMod 19) : (r^a.val*x) z = x (z-a) := by
  rw [r,AddMonoidAlgebra.single_pow,AddMonoidAlgebra.single_mul_apply]
  simp [nsmul_eq_mul,sub_eq_add_neg,add_comm]

theorem shift (a : ZMod 19) (u : ZMod 19 → ZMod 19) :
    θ (fun z => u (z+a)) = r^a.val * θ u := by
  apply AddMonoidAlgebra.ext
  intro z
  rw [coeff_shift,coeff_theta,coeff_theta]
  congr 1
  abel

private def constants : ZMod 19 →+* D := AddMonoidAlgebra.singleZeroRingHom

private theorem characteristic : CharP D 19 where
  cast_eq_zero_iff n := by
    have hi : Function.Injective constants := by
      intro x y he
      have hh := congrArg (fun v : D => v 0) he
      simpa [constants,AddMonoidAlgebra.singleZeroRingHom,AddMonoidAlgebra.single_apply] using hh
    rw [← CharP.cast_eq_zero_iff (ZMod 19) 19 n, ← map_natCast constants n,
      map_eq_zero_iff constants hi]

theorem cyclic : r^19 = 1 := by
  rw [r,AddMonoidAlgebra.single_pow,AddMonoidAlgebra.one_def]
  simp [nsmul_eq_mul,show (19:ZMod 19) = 0 by decide]

theorem nilpotent : (r - 1)^19 = 0 := by
  letI := characteristic
  rw [sub_pow_char,cyclic,one_pow,sub_self]

private def evaluate (z : ZMod 19) : D →+ ZMod 19 where
  toFun x := x z
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem expansion (x : D) :
    x = ∑ i : ZMod 19, (AddMonoidAlgebra.single i (x i) : D) := by
  apply AddMonoidAlgebra.ext
  intro j
  change x j = evaluate j (∑ i : ZMod 19, (AddMonoidAlgebra.single i (x i) : D))
  rw [map_sum]
  simp [evaluate,AddMonoidAlgebra.single_apply]

/-- Frobenius kills every nonconstant augmentation term of the cyclic group
algebra. This identity certifies all the unit pivots simultaneously. -/
theorem frobenius_formula (x : D) :
    x^19 = AddMonoidAlgebra.single 0 ((∑ z : ZMod 19, x z)^19) := by
  letI := characteristic
  have h (i : ZMod 19) :
      (AddMonoidAlgebra.single i (x i) : D)^19 = constants ((x i)^19) := by
    rw [AddMonoidAlgebra.single_pow]
    change AddMonoidAlgebra.single ((19:ℕ) • i) _ = AddMonoidAlgebra.single 0 _
    simp [nsmul_eq_mul,show (19:ZMod 19) = 0 by decide]
  calc
    x^19 = (∑ i : ZMod 19, (AddMonoidAlgebra.single i (x i) : D))^19 :=
      congrArg (fun a : D => a^19) (expansion x)
    _ = constants ((∑ z : ZMod 19, x z)^19) := by
      rw [sum_pow_char,sum_pow_char,map_sum]
      exact Finset.sum_congr rfl (fun i _ => h i)
    _ = _ := rfl

theorem unit_of_sum (x : D) (h : ∑ z : ZMod 19, x z ≠ 0) : IsUnit x := by
  apply (isUnit_pow_iff (by decide : 19≠0)).mp
  rw [frobenius_formula]
  have hu : IsUnit (∑ z : ZMod 19, x z) := by
    obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (∑ z : ZMod 19, x z)
    rw [← hn] at h ⊢
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 19)]
    exact mt (ZMod.natCast_zmod_eq_zero_iff_dvd n 19).mpr h
  exact (hu.pow 19).map constants

end

end Heisenberg.NineteenTransfer
