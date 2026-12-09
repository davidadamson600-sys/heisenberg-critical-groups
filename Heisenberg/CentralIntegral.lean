import Heisenberg.IntegralNumerator
import Heisenberg.CyclotomicDescent
import Heisenberg.TreeFactors

/-!
A determinant bound suffices for integrality of the nonlinear contribution.
We first identify this contribution as a rational number by the original
inverse formula. The Fourier numerator lemma supplies the second copy of p
needed to descend it. No spectral projection estimate is used in this step.
-/

namespace Heisenberg.CentralIntegral

open AbelianValuation AbelianPairing InversePairing Fourier TreeProduct CyclotomicDescent

variable {p : ℕ} [hp' : Fact p.Prime] {K : Type*} [Field K] [CharZero K]

def values (K : Type*) [Field K] (x : Vertex p → ℤ) (v : Vertex p) : K := (x v : K)

private theorem cast_zero (x : Vertex p → ℤ) (hx : ∑ v, x v = 0) :
    ∑ v, values K x v = 0 := by
  simpa [values] using congrArg (Int.castRingHom K) hx

noncomputable def term (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (x y : Vertex p → ℤ) : K :=
  ∑ i, ∑ u, ∑ s : {s : ZMod p // s ≠ 0}, raw ψ (values K x) u s.val i *
    solveBlock hp t ψ hψ (-u) (-s.val) (neg_ne_zero.mpr s.property)
      (raw ψ (values K y) (-u) (-s.val)) i

private theorem rational (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (x y : Vertex p → ℤ) (hx : ∑ v, x v = 0) (hy : ∑ v, y v = 0) :
    ∃ q : ℚ, (p:K)*term hp t ψ hψ x y = algebraMap ℚ K q := by
  let X := values ℚ x
  let Y := values ℚ y
  let f := algebraMap ℚ K
  refine ⟨(p:ℚ)*((p:ℚ)^2*pairing t X Y - (p:ℚ)*basePairing (project X) (project Y)),?_⟩
  have fact := inverse_formula hp t ψ hψ _ _ (cast_zero (K:=K) x hx) (cast_zero (K:=K) y hy)
  have ex : values K x = fun v => f (X v) := by funext v; simp [f,X,values]
  have ey : values K y = fun v => f (Y v) := by funext v; simp [f,Y,values]
  have eq : term hp t ψ hψ x y = (p:K)^2*pairing t (values K x) (values K y) -
      (p:K)*basePairing (project (values K x)) (project (values K y)) := by
    change _ = _ - _
    rw [fact,add_sub_cancel_left]
    rfl
  have hx' : ∑ v, X v = 0 := cast_zero x hx
  have hy' : ∑ v, Y v = 0 := cast_zero y hy
  rw [eq,basePairing_project hp t _ _ (cast_zero x hx) (cast_zero y hy),
    basePairing_project hp t _ _ hx' hy',ex,ey,pairing_base_change hp t X Y hy',
    potential_base_change hp t Y hy']
  simp only [project,f,map_mul,map_sub,map_pow,map_natCast,map_sum]

private theorem map_det (ι : Order p →+* K) (ψ : AddChar (ZMod p) K)
    (h₁ : ψ 1 = ι (root p)) (s t : ZMod p) :
    ι (centralMatrix (root p) t s).det = (blockLin t 0 (dilate ψ s)).det := by
  rw [RingHom.map_det,map_centralMatrix,←h₁,←centralMatrix_action]
  exact (LinearMap.det_toLin' _).symm

/-- The central term is p-integral when the order of the one cyclic block
is strictly less than twice the order of p. -/
theorem integral (hp : 5 ≤ p) (t : ZMod p) (ι : Order p →+* K) (hi : Function.Injective ι)
    (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) (h₁ : ψ 1 = ι (root p))
    {d : ℕ} (hd : ExactPower (root p-1) (centralMatrix (root p) t 1).det d)
    (hlt : d < p-1+(p-1)) (x y : Vertex p → ℤ) (hx : ∑ v, x v = 0)
    (hy : ∑ v, y v = 0) : ∃ r : ZMod p, Reduces (term hp t ψ hψ x y) r := by
  have hι (a : ZMod p) : ∃ z : Order p, ι z = ψ a := by
    refine ⟨(root p)^a.val,?_⟩
    rw [map_pow,←h₁,←ψ.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  have hn : ι (root p-1) ≠ 0 := by
    rw [Ne,map_eq_zero_iff ι hi]
    exact sub_ne_zero.mpr (root_ne_one p)
  obtain ⟨v,hv⟩ := (prime_order p).1
  have hz : Vanishes ι (residue p) ((p:K)*term hp t ψ hψ x y) := by
    unfold term
    rw [Finset.mul_sum]
    apply CyclotomicDescent.sum
    intro i
    rw [Finset.sum_comm,Finset.mul_sum]
    apply CyclotomicDescent.sum
    intro s
    have hs := neg_ne_zero.mpr s.property
    have hc := conjugate_order _ hs hd
    rw [conjugate_central_det t _ hs] at hc
    obtain ⟨u,hu,hu'⟩ := (order_iff_unit_residue _ _).mp hc
    obtain ⟨w,hw⟩ := IntegralNumerator.numerator ι ψ hι hp t hψ x y s.val s.property i
    rw [←map_det ι ψ h₁] at hw
    exact of_numerator (by rw [map_sub,residue_root,map_one,sub_self]) hn hv hu hu' hlt hw
  obtain ⟨q,hq⟩ := rational hp t ψ hψ x y hx hy
  apply Reduces.div_prime
  apply hz.descend hi q.den q.den_ne_zero q.num
  rw [hq]
  simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ K) q.den_mul_eq_num

theorem depth_bound (hp : 7 ≤ p) (t : ZMod p) :
    p-1+depth t < p-1+(p-1) := by unfold depth; split_ifs <;> omega

end Heisenberg.CentralIntegral
