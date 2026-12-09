import Heisenberg.Neighbors
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin

namespace Heisenberg.Fourier

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]

/-- The Fourier subspace for the y and central z coordinates. -/
def wave (χ ψ : AddChar (ZMod p) k) (a : ZMod p → k) (v : Vertex p) : k :=
  χ v.2.1 * ψ v.2.2 * a v.1

def block (t : ZMod p) (χ ψ : AddChar (ZMod p) k) (a : ZMod p → k) (x : ZMod p) : k :=
  (6 - χ 1 * ψ x - χ (-1) * ψ (-x)) * a x
  - (1 + χ 1 * ψ (x+t)) * a (x+1)
  - (1 + χ (-1) * ψ (-x+1-t)) * a (x-1)

theorem wave_injective (χ ψ : AddChar (ZMod p) k) : Function.Injective (wave χ ψ) := by
  intro a b h
  funext x
  simpa [wave] using congrFun h (x,0,0)

/-- Base change of the original integer Laplacian to the coefficient field. -/
def scalarLap (t : ZMod p) : Matrix (Vertex p) (Vertex p) k :=
  (laplacian p t).map (Int.castRingHom k)

theorem scalarLap_apply (hp : 5 ≤ p) (t : ZMod p) (f : Vertex p → k) (v : Vertex p) :
    (scalarLap t).mulVec f v = 6*f v - ∑ i : Fin 6, f (six t v i) := by
  classical
  have ent (w : Vertex p) : scalarLap t v w * f w =
      (if w = v then 6*f w else 0) - (if (graph p t).Adj v w then f w else 0) := by
    by_cases h : w = v <;> by_cases ha : (graph p t).Adj v w <;>
      simp [scalarLap, laplacian, h, Ne.symm, ha, sub_mul]
  change (∑ w, scalarLap t v w * f w) = _
  simp_rw [ent]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_right_inj]
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter ((graph p t).Adj v) = Finset.univ.image (six t v) := by
    ext w
    simp [adj_iff_six]
  rw [he, Finset.sum_image (six_injective hp t v).injOn]

theorem block_action (hp : 5 ≤ p) (t : ZMod p) (χ ψ : AddChar (ZMod p) k) (a : ZMod p → k) :
    (scalarLap t).mulVec (wave χ ψ a) = wave χ ψ (block t χ ψ a) := by
  funext v
  obtain ⟨x,y,z⟩ := v
  rw [scalarLap_apply hp]
  simp [Fin.sum_univ_succ, six, stepA, stepB, stepC, backA, backB, backC, wave, block,
    sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

def dilate (ψ : AddChar (ZMod p) k) (s : ZMod p) : AddChar (ZMod p) k where
  toFun y := ψ (s*y)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [mul_add, AddChar.map_add_eq_mul]

/-- The p blocks with the same central character agree up to a shift of the x index. -/
theorem block_shift (t s : ZMod p) (ψ : AddChar (ZMod p) k) (a : ZMod p → k) (x : ZMod p) :
    block t (dilate ψ s) ψ (fun z => a (z+s)) x = block t 0 ψ a (x+s) := by
  have e₁ : x+1+s = x+s+1 := by ring
  have e₂ : x-1+s = x+s-1 := by ring
  dsimp only [block]
  rw [e₁,e₂]
  simp [dilate, sub_eq_add_neg, neg_add_rev, AddChar.map_add_eq_mul]
  ring

variable [CharZero k]

theorem orthogonality (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0) (a : ZMod p) :
    (∑ x : ZMod p, ψ (a*x)) = if a=0 then (p:k) else 0 := by
  classical
  by_cases ha : a=0
  · simp [ha]
  · rw [if_neg ha]
    exact (Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun v => ψ v)).trans (AddChar.sum_eq_zero_iff_ne_zero.mpr hψ)

def synth (ψ : AddChar (ZMod p) k) : (ZMod p → k) →ₗ[k] (ZMod p → k) where
  toFun a x := ∑ u, ψ (u*x) * a u
  map_add' a b := by ext x; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c a := by ext x; simp [Finset.mul_sum, mul_left_comm]

theorem synth_twice (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0) (a : ZMod p → k) (x : ZMod p) :
    synth ψ (synth ψ a) x = (p:k)*a (-x) := by
  classical
  change (∑ y, ψ (y*x) * ∑ u, ψ (u*y)*a u) = _
  simp_rw [Finset.mul_sum, ← mul_assoc, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  have arg (u y : ZMod p) : y*x+u*y=(x+u)*y := by ring
  simp_rw [arg, ← Finset.sum_mul, orthogonality ψ hψ]
  rw [Finset.sum_eq_single (-x)]
  · simp
  · intro b _ hb
    have h : x+b ≠ 0 := fun hh => hb (by linear_combination hh)
    simp [h]
  · simp

theorem synth_bijective (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0) :
    Function.Bijective (synth ψ) := by
  have hi : Function.Injective (synth ψ) := by
    intro a b h
    funext u
    have he := congrArg (fun f : ZMod p → k => synth ψ f (-u)) h
    simp only [synth_twice ψ hψ, neg_neg] at he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) he
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

/-- The character-coordinate synthesis for the whole graph, at fixed first coordinate. -/
def expand (ψ : AddChar (ZMod p) k) (b : ZMod p → ZMod p → ZMod p → k) : Vertex p → k :=
  ∑ u, ∑ s, wave (dilate ψ u) (dilate ψ s) (b u s)

omit [CharZero k] in
theorem expand_apply (ψ : AddChar (ZMod p) k) (b : ZMod p → ZMod p → ZMod p → k)
    (x y z : ZMod p) :
    expand ψ b (x,y,z) = synth ψ (fun u => synth ψ (fun s => b u s x) z) y := by
  simp [expand, synth, wave, dilate, Finset.mul_sum, mul_assoc]

theorem expand_bijective (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0) :
    Function.Bijective (expand ψ) := by
  let E := LinearEquiv.ofBijective (synth ψ) (synth_bijective ψ hψ)
  have right (a : ZMod p → k) : synth ψ (E.symm a) = a := E.apply_symm_apply a
  constructor
  · intro b c he
    funext u s x
    have h₁ (z : ZMod p) : (fun u => synth ψ (fun s => b u s x) z) =
        (fun u => synth ψ (fun s => c u s x) z) := by
      apply E.injective
      funext y
      exact (expand_apply ψ b x y z).symm.trans ((congrFun he (x,y,z)).trans (expand_apply ψ c x y z))
    have h₂ : (fun s => b u s x) = (fun s => c u s x) := by
      apply E.injective
      exact funext (fun z => congrFun (h₁ z) u)
    exact congrFun h₂ s
  · intro f
    refine ⟨fun u s x => E.symm (fun z => E.symm (fun y => f (x,y,z)) u) s, ?_⟩
    funext v
    obtain ⟨x,y,z⟩ := v
    rw [expand_apply]
    simp only [right]

omit [CharZero k] in
/-- In Fourier coordinates the entire Laplacian acts by these independent blocks. -/
theorem expand_blocks (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) k)
    (b : ZMod p → ZMod p → ZMod p → k) :
    (scalarLap t).mulVec (expand ψ b) =
      expand ψ (fun u s => block t (dilate ψ u) (dilate ψ s) (b u s)) := by
  change (scalarLap t).mulVecLin (expand ψ b) = _
  simp only [expand, map_sum, Matrix.mulVecLin_apply, block_action hp]

end Heisenberg.Fourier
