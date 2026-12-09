import Heisenberg.Arithmetic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Heisenberg

variable {p : ℕ} [hp' : Fact p.Prime]

def middle (p : ℕ) : ZMod p := (p / 2 : ℕ)

theorem middle_eq {p : ℕ} [h : Fact p.Prime] (hp : 5 ≤ p) :
    2*middle p+1 = 0 := by
  have hodd := Nat.Prime.mod_two_eq_one_iff_ne_two.mpr (show p ≠ 2 by omega)
  have ht : 2*(p/2)+1=p := by omega
  change (2:ZMod p) * ((p/2:ℕ) : ZMod p) + 1 = 0
  exact_mod_cast (show ((2*(p/2)+1:ℕ) : ZMod p) = 0 by rw [ht, ZMod.natCast_self])

variable {k : Type*} [Field k] [Algebra (ZMod p) k]

def oscillatorValue (κ : k) (i : ZMod p) : k :=
  κ * algebraMap (ZMod p) k (3*(2*i+1))

theorem oscillator_values_injective (hp : 5 ≤ p) {κ : k} (hκ : κ ≠ 0) :
    Function.Injective (oscillatorValue (p := p) κ) := by
  intro i j hij
  have h := (algebraMap (ZMod p) k).injective (mul_left_cancel₀ hκ hij)
  exact mul_left_cancel₀ (two_ne hp) (add_right_cancel (mul_left_cancel₀ (three_ne hp) h))

theorem oscillator_zero_iff (hp : 5 ≤ p) {κ : k} (hκ : κ ≠ 0) (i : ZMod p) :
    oscillatorValue κ i = 0 ↔ i = middle p := by
  have h : oscillatorValue κ (middle p) = 0 := by simp [oscillatorValue, middle_eq hp]
  rw [← h]
  exact (oscillator_values_injective hp hκ).eq_iff

def oscillator (κ : k) : (ZMod p → k) →ₗ[k] (ZMod p → k) where
  toFun f i := oscillatorValue κ i * f i
  map_add' f g := by ext; simp [mul_add]
  map_smul' a f := by ext; simp [mul_left_comm]

/-- The kernel of the diagonal operator in (3) is precisely the middle coordinate. -/
def oscillatorKernel (hp : 5 ≤ p) {κ : k} (hκ : κ ≠ 0) :
    LinearMap.ker (oscillator (p := p) κ) ≃ₗ[k] k where
  toFun f := f.val (middle p)
  invFun a := ⟨fun i => if i = middle p then a else 0, by
    change (fun i => oscillatorValue κ i * (if i = middle p then a else 0)) = 0
    ext i
    by_cases hi : i = middle p <;> simp [hi, (oscillator_zero_iff hp hκ _).mpr rfl]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i = middle p
    · simp [hi]
    · have hz : oscillatorValue κ i * f.val i = 0 := congrFun f.property i
      have hvi := (mul_eq_zero.mp hz).resolve_left (fun hh => hi ((oscillator_zero_iff hp hκ i).mp hh))
      simp [hi, hvi]
  right_inv a := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem oscillator_rank (hp : 5 ≤ p) {κ : k} (hκ : κ ≠ 0) :
    Module.finrank k (LinearMap.range (oscillator (p := p) κ)) + 1 = p := by
  have hker := (oscillatorKernel (p := p) hp hκ).finrank_eq
  have hr := (oscillator (p := p) κ).finrank_range_add_finrank_ker
  simpa [hker, Module.finrank_fintype_fun_eq_card] using hr

end Heisenberg
