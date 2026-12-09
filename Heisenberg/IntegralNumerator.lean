import Heisenberg.FourierCramer
import Heisenberg.TreeProduct

/-!
The numerator of the inverse central block, summed in the horizontal
Fourier variable, is a multiple of p in the coefficient ring. We use the
polynomial dependence of Cramer's numerators on the frequency. This does
not require a lift of a residue-field eigenbasis.
-/

namespace Heisenberg.IntegralNumerator

open Fourier InversePairing FourierSums TreeProduct

variable {p : ℕ} [Fact p.Prime] {D K : Type*} [CommRing D] [Field K]
  (ι : D →+* K) (ψ : AddChar (ZMod p) K) (hι : ∀ a, ∃ z, ι z = ψ a)

include hι in
private theorem phase_const (a : ZMod p) : Integral ι ψ (fun _ => ψ a) := by
  obtain ⟨d,hd⟩ := hι a
  rw [←hd]
  exact constant _

include hι in
private theorem raw_integral (g : Vertex p → ℤ) (r s i : ZMod p) :
    Integral ι ψ (fun u => raw ψ (fun v => (g v:K)) (r*u) s i) := by
  change Integral ι ψ (fun u => ∑ z, ψ (z*(-s)) *
    ∑ y, ψ (y * -(r*u)) * (g (i,y,z):K))
  refine FourierSums.sum _ (fun z u => ψ (z*(-s)) *
    ∑ y, ψ (y * -(r*u)) * (g (i,y,z):K)) ?_
  intro z
  apply (phase_const ι ψ hι _).mul
  refine FourierSums.sum _ (fun y u => ψ (y * -(r*u)) * (g (i,y,z):K)) ?_
  intro y
  have h : Integral ι ψ (fun _ => (g (i,y,z):K)) := by
    simpa using constant (ι:=ι) (ψ:=ψ) (g (i,y,z):D)
  have e (u : ZMod p) : y * -(r*u) = (-(y*r))*u := by ring
  simp only [e]
  exact (phase _).mul h

private def A (t s u : ZMod p) :=
  LinearMap.toMatrix' (blockLin t (dilate ψ (-u)) (dilate ψ (-s)))

include hι in
private theorem entries (t s i j : ZMod p) : Integral ι ψ (fun u => A ψ t s u i j) := by
  have h₁ : Integral ι ψ (fun _ => (1:K)) := by simpa using constant (ι:=ι) (ψ:=ψ) 1
  have h₆ : Integral ι ψ (fun _ => (6:K)) := by simpa [map_ofNat] using constant (ι:=ι) (ψ:=ψ) 6
  have hind (x : ZMod p) : Integral ι ψ (fun _ => if x=j then (1:K) else 0) := by
    by_cases h : x=j
    · simpa [h] using h₁
    · simpa [h] using constant (ι:=ι) (ψ:=ψ) 0
  have hphase (x y : ZMod p) :
      Integral ι ψ (fun u => (dilate ψ (-u)) x * (dilate ψ (-s)) y) := by
    have e (u : ZMod p) : -u*x=(-x)*u := by ring
    change Integral ι ψ (fun u => ψ (-u*x) * ψ (-s*y))
    simp only [e]
    exact (phase _).mul (phase_const ι ψ hι _)
  simp only [A,LinearMap.toMatrix'_apply]
  exact ((((h₆.sub (hphase 1 i)).sub (hphase (-1) (-i))).mul (hind i)).sub
    ((h₁.plus (hphase 1 (i+t))).mul (hind (i+1)))).sub
      ((h₁.plus (hphase (-1) (-i+1-t))).mul (hind (i-1)))

variable [CharZero K]

include hι in
theorem numerator (hp : 5 ≤ p) (t : ZMod p) (hψ : ψ ≠ 0)
    (x y : Vertex p → ℤ) (s : ZMod p) (hs : s ≠ 0) (i : ZMod p) :
    ∃ w : D, (blockLin t 0 (dilate ψ (-s))).det *
      (∑ u, raw ψ (fun v => (x v:K)) u s i *
        solveBlock hp t ψ hψ (-u) (-s) (neg_ne_zero.mpr hs)
          (raw ψ (fun v => (y v:K)) (-u) (-s)) i) = (p:K)*ι w := by
  let b := fun u : ZMod p => raw ψ (fun v => (y v:K)) (-u) (-s)
  let sol := fun u : ZMod p => solveBlock hp t ψ hψ (-u) (-s) (neg_ne_zero.mpr hs) (b u)
  have hb (j : ZMod p) : Integral ι ψ (fun u => b u j) := by
    simpa [b] using raw_integral ι ψ hι y (-1) (-s) j
  have hx : Integral ι ψ (fun u => raw ψ (fun v => (x v:K)) u s i) := by
    simpa using raw_integral ι ψ hι x 1 s i
  have hi := hx.mul (cramer_integral (A ψ t s) b (entries ι ψ hι t s) hb i)
  obtain ⟨w,hw⟩ := hi.total (orthogonality ψ hψ)
  refine ⟨w,?_⟩
  rw [←hw,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have he : (A ψ t s u).mulVec (sol u) = b u := by
    rw [←Matrix.toLin'_apply,A,Matrix.toLin'_toMatrix']
    exact (LinearEquiv.ofBijective _ (block_bijective hp t ψ hψ (-u) (-s)
      (neg_ne_zero.mpr hs))).apply_symm_apply (b u)
  rw [cramer_solution _ _ _ he,A,LinearMap.det_toMatrix',
    block_det t ψ (-u) (-s) (neg_ne_zero.mpr hs)]
  exact mul_left_comm _ _ _

end Heisenberg.IntegralNumerator
