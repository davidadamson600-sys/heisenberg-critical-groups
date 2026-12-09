import Heisenberg.TreeFactors

namespace Heisenberg.CentralCharacter

open AbelianValuation TreeProduct Fourier

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def χ (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) (Order p) where
  toFun a := (root p)^a.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [ZMod.val_add,root_power_mod,pow_add]

theorem χ_apply (a : ZMod p) : χ p a = (root p)^a.val := rfl

theorem χ_one (p : ℕ) [hp : Fact p.Prime] : χ p 1 = root p := by
  rw [χ_apply,ZMod.val_one'' hp.out.ne_one,pow_one]

theorem χ_conjugate (s : ZMod p) (hs : s≠0) (a : ZMod p) :
    conjugate s hs (χ p a) = χ p (s*a) := by
  rw [χ_apply,χ_apply,map_pow,conjugate_root,ZMod.val_mul,root_power_mod,pow_mul]

variable {K : Type*} [Field K] {j : Order p →+* K} {ψ : AddChar (ZMod p) K}

theorem character_map (h₁ : ψ 1 = j (root p)) (a : ZMod p) :
    j (χ p a) = ψ a := by
  rw [χ_apply,map_pow,←h₁,←ψ.map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

theorem conjugate_map (h₁ : ψ 1 = j (root p)) (s : ZMod p) (hs : s≠0) (a : ZMod p) :
    (j.comp (conjugate s hs)) (χ p a) = dilate ψ s a := by
  rw [RingHom.comp_apply,χ_conjugate,character_map h₁]
  rfl

end Heisenberg.CentralCharacter
