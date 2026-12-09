import Heisenberg.Neighbors
import Heisenberg.Lattice
import Mathlib.Algebra.BigOperators.Fin

namespace Heisenberg

variable {p : ℕ} [Fact p.Prime]

private theorem lap_symm (t : ZMod p) (v w : Vertex p) :
    laplacian p t v w = laplacian p t w v := by
  by_cases h : v = w
  · subst w
    rfl
  · by_cases ha : (graph p t).Adj v w
    · simp [laplacian, h, Ne.symm h, ha, ha.symm]
    · have hb : ¬ (graph p t).Adj w v := fun h' => ha h'.symm
      simp [laplacian, h, Ne.symm h, ha, hb]

/-- Weighted sum of the non-root coefficients, reduced modulo p. -/
def moment (φ : Vertex p → ZMod p) : (NonRoot p → ℤ) →ₗ[ℤ] ZMod p where
  toFun x := ∑ i, (x i : ZMod p) * φ i.val
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' n x := by simp [zsmul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem lap_column (hp : 5 ≤ p) (t : ZMod p) (φ : Vertex p → ZMod p)
    (v : Vertex p) :
    (∑ w, (laplacian p t w v : ZMod p) * φ w) =
      6 * φ v - ∑ i : Fin 6, φ (six t v i) := by
  classical
  have eqw (w : Vertex p) : (laplacian p t w v : ZMod p) * φ w =
      (if w = v then 6 * φ w else 0) - (if (graph p t).Adj v w then φ w else 0) := by
    rw [lap_symm t w v]
    by_cases h : w = v <;> by_cases h' : (graph p t).Adj v w <;>
      simp [laplacian, h, Ne.symm, h', sub_mul]
  rw [Finset.sum_congr rfl (fun w _ => eqw w), Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  rw [← Finset.sum_filter]
  have eqS : Finset.univ.filter ((graph p t).Adj v) = Finset.univ.image (six t v) := by
    ext w
    simp [adj_iff_six]
  rw [eqS, Finset.sum_image (six_injective hp t v).injOn]

private theorem reduced_column (hp : 5 ≤ p) (t : ZMod p) (φ : Vertex p → ZMod p)
    (h0 : φ (origin p) = 0) (hh : ∀ v, ∑ i : Fin 6, φ (six t v i) = 6*φ v)
    (j : NonRoot p) :
    ∑ i : NonRoot p, (reducedLaplacian p t i j : ZMod p) * φ i.val = 0 := by
  have h := lap_column hp t φ j.val
  rw [hh, sub_self] at h
  rw [← (Equiv.optionSubtypeNe (origin p)).sum_comp, Fintype.sum_option] at h
  simpa [reducedLaplacian, h0] using h

private theorem moment_kills (hp : 5 ≤ p) (t : ZMod p) (φ : Vertex p → ZMod p)
    (h0 : φ (origin p) = 0) (hh : ∀ v, ∑ i : Fin 6, φ (six t v i) = 6*φ v) :
    LinearMap.range (reducedLaplacian p t).mulVecLin ≤ LinearMap.ker (moment φ) := by
  rintro _ ⟨x,rfl⟩
  change (∑ i : NonRoot p, ((∑ j : NonRoot p, reducedLaplacian p t i j * x j : ℤ) : ZMod p)
    * φ i.val) = 0
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [show ∀ i : NonRoot p, (reducedLaplacian p t i j : ZMod p) * x j * φ i.val =
      (x j : ZMod p) * ((reducedLaplacian p t i j : ZMod p) * φ i.val) from fun _ => by ring]
  rw [← Finset.mul_sum, reduced_column hp t φ h0 hh, mul_zero]

def harmonicCharacter (hp : 5 ≤ p) (t : ZMod p) (φ : Vertex p → ZMod p)
    (h0 : φ (origin p) = 0) (hh : ∀ v, ∑ i : Fin 6, φ (six t v i) = 6*φ v) :
    CriticalGroup p t →ₗ[ℤ] ZMod p :=
  (LinearMap.range (reducedLaplacian p t).mulVecLin).liftQ (moment φ) (moment_kills hp t φ h0 hh)

def coordX (v : Vertex p) : ZMod p := v.1
def coordY (v : Vertex p) : ZMod p := v.2.1
def coordZ (v : Vertex p) : ZMod p := 2*v.2.2 - v.1*v.2.1

theorem harmonic_coordinates (t : ZMod p) (v : Vertex p) :
    (∑ i : Fin 6, coordX (six t v i)) = 6*coordX v ∧
    (∑ i : Fin 6, coordY (six t v i)) = 6*coordY v ∧
    (∑ i : Fin 6, coordZ (six t v i)) = 6*coordZ v := by
  obtain ⟨x,y,z⟩ := v
  simp [Fin.sum_univ_succ, six, stepA, stepB, stepC, backA, backB, backC, coordX, coordY, coordZ]
    <;> constructor <;> (try constructor) <;> ring

/-- Three explicit characters on the integral critical group. -/
def momentMap (hp : 5 ≤ p) (t : ZMod p) : CriticalGroup p t →ₗ[ℤ] Vertex p :=
  (harmonicCharacter hp t coordX (by rfl) (fun v => (harmonic_coordinates t v).1)).prod
    ((harmonicCharacter hp t coordY (by rfl) (fun v => (harmonic_coordinates t v).2.1)).prod
    (harmonicCharacter hp t coordZ (by simp [coordZ, origin])
      (fun v => (harmonic_coordinates t v).2.2)))

private def chip (t : ZMod p) (v : NonRoot p) : CriticalGroup p t :=
  Submodule.Quotient.mk (Pi.single v (1 : ℤ))

private theorem character_chip (hp : 5 ≤ p) (t : ZMod p) (φ : Vertex p → ZMod p)
    (h0 : φ (origin p) = 0) (hh : ∀ v, ∑ i : Fin 6, φ (six t v i) = 6*φ v)
    (v : NonRoot p) : harmonicCharacter hp t φ h0 hh (chip t v) = φ v.val := by
  change (∑ i : NonRoot p, (((Pi.single v (1:ℤ) : NonRoot p → ℤ) i : ℤ) : ZMod p) * φ i.val) = φ v.val
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

theorem moment_surjective (hp : 5 ≤ p) (t : ZMod p) : Function.Surjective (momentMap hp t) := by
  have hchip (v : NonRoot p) : momentMap hp t (chip t v) =
      (coordX v.val, coordY v.val, coordZ v.val) := by
    simp [momentMap, character_chip]
  let a : NonRoot p := ⟨(1,0,0), by simp [origin]⟩
  let b : NonRoot p := ⟨(0,1,0), by simp [origin]⟩
  let c : NonRoot p := ⟨(0,0,1), by simp [origin]⟩
  rintro ⟨x,y,z⟩
  obtain ⟨i,hi⟩ := ZMod.intCast_surjective x
  obtain ⟨j,hj⟩ := ZMod.intCast_surjective y
  obtain ⟨l,hl⟩ := ZMod.intCast_surjective (z/2)
  refine ⟨i • chip t a + j • chip t b + l • chip t c, ?_⟩
  simp [map_add, hchip, a, b, c, coordX, coordY, coordZ, zsmul_eq_mul,
    hi, hj, hl, two_ne hp]

end Heisenberg
