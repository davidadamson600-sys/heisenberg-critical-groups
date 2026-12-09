import Heisenberg.GraphPairings
import Heisenberg.AbelianQuotient
import Heisenberg.IntegralSplitting

namespace Heisenberg.GraphRows

open Matrix GreenLayer IntegralLayers GraphPairings AbelianPairing GraphPresentation
noncomputable section

variable {p : ℕ} [hp' : Fact p.Prime] {d : ℕ}
  {K : Type*} [Field K] [CharZero K] {t : ZMod p}
  {B : Matrix (NonRoot p) (NonRoot p) ℤ}

theorem lattice_iff (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0)
    (hi : CentralIntegral hp t ψ hψ) (hd : ¬p ∣ d)
    (hB : ∀ x y : Source p, (d:K)*top K t x y = ((x ⬝ᵥ B.mulVec y:ℤ):K)) (y : Source p) :
    y ∈ lattice p B ↔ integral p (projectIntegral p y) ∈ Weak p := by
  change reduce p (B.mulVec y)=0 ↔ _
  rw [←zero_column,←weak_iff hp ψ hψ]
  constructor
  · intro h v
    obtain ⟨x,rfl⟩ := project_surjective p v
    exact (top_reduction hp t ψ hψ hi x y 0).mp ((scaled_zero hd (hB x y)).mpr (h x))
  · intro h x
    exact (scaled_zero hd (hB x y)).mp
      ((top_reduction hp t ψ hψ hi x y 0).mpr (h (projectIntegral p x)))

/-- Remove the common prime-to-p cofactor on the middle rows. -/
def rows (p d : ℕ) [Fact p.Prime] (B : Matrix (NonRoot p) (NonRoot p) ℤ) :
    lattice p B →ₗ[ℤ] (lattice p B → ZMod p) :=
  (d : ZMod p)⁻¹ • pairing p B

theorem rows_finite : Finite (LinearMap.range (rows p d B)) := by
  let f (v : NonRoot p → ZMod p) := fun y : lattice p B => (d:ZMod p)⁻¹ * (v ⬝ᵥ reduce p y.val)
  have h : (LinearMap.range (rows p d B) : Set _) ⊆ Set.range f := by
    rintro _ ⟨x,rfl⟩
    exact ⟨divided p B x,rfl⟩
  exact (Set.finite_range f).subset h

theorem rows_card (hd : ¬ p ∣ d) :
    Nat.card (LinearMap.range (pairing p B)) = Nat.card (LinearMap.range (rows p d B)) := by
  have h : (d:ZMod p)≠0 := by rwa [Ne,ZMod.natCast_zmod_eq_zero_iff_dvd]
  have e : LinearMap.ker (pairing p B)=LinearMap.ker (rows p d B) := by
    ext x
    change pairing p B x=0 ↔ (d:ZMod p)⁻¹ • pairing p B x=0
    rw [smul_eq_zero,inv_eq_zero,or_iff_right h]
  exact Nat.card_congr ((pairing p B).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ e).trans (rows p d B).quotKerEquivRange)).toEquiv

theorem rows_value (x y : lattice p B) :
    rows p d B x y = ((y.val ⬝ᵥ divide B x:ℤ):ZMod p) / (d:ZMod p) := by
  change (d:ZMod p)⁻¹ * (reduce p (divide B x) ⬝ᵥ reduce p y.val) = _
  rw [reduce_dot,dotProduct_comm,div_eq_mul_inv,mul_comm]

theorem rows_symmetric (hs : B.transpose=B) (x y : lattice p B) :
    rows p d B x y=rows p d B y x := by
  have he : y.val ⬝ᵥ divide B x=x.val ⬝ᵥ divide B y := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp'.out.ne_zero)
    rw [←smul_eq_mul,←dotProduct_smul,←smul_eq_mul,←dotProduct_smul,divided_exact,divided_exact,
      Matrix.mulVecLin_apply,Matrix.mulVecLin_apply]
    rw [dotProduct_mulVec,←Matrix.mulVec_transpose,hs,dotProduct_comm]
  rw [rows_value,rows_value,he]

/-- A genuine integral Laplacian relation and p-fold multiples of divisors
give zero rows in the middle pairing, even if their divided columns differ. -/
theorem rows_relations (hs : B.transpose=B) (hBA : B * reducedLaplacian p t=(p^3*d) • 1)
    (x : lattice p B) (u v : Source p)
    (h : x.val=(reducedLaplacian p t).mulVecLin u + p • v) : rows p d B x=0 := by
  have e : divide B x = (p^2*d) • u + B.mulVecLin v := by
    have he : (p:ℤ) • divide B x = (p:ℤ) • ((p^2*d) • u + B.mulVecLin v) := by
      rw [divided_exact,h,map_add,map_nsmul,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec,hBA,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,
        Nat.cast_smul_eq_nsmul,smul_add,smul_smul,show p*(p^2*d) = p^3*d by ring]
    funext i
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp'.out.ne_zero) (congrFun he i)
  have h0 : pairing p B x = 0 := by
    apply (pairing_radical B hs x).mpr
    refine ⟨v,?_⟩
    change reduce p (B.mulVecLin v)=reduce p (divide B x)
    rw [e,map_add,map_nsmul]
    ext i
    simp [nsmul_eq_mul]
  change (d:ZMod p)⁻¹ • pairing p B x=0
  rw [h0,smul_zero]

/-- Reduction of the actual middle pairing follows by cancelling exactly
one p in characteristic zero, before taking any residue. -/
theorem rows_reduction (hd : ¬p ∣ d)
    (hB : ∀ x y : Source p, (d:K)*top K t x y = ((x ⬝ᵥ B.mulVec y:ℤ):K))
    (x y : lattice p B) :
    Reduces ((p:K)^2 * InversePairing.pairing t (castDiv K y.val) (castDiv K x.val))
      (rows p d B x y) := by
  have hn : (d:ZMod p)≠0 := by rwa [Ne,ZMod.natCast_zmod_eq_zero_iff_dvd]
  have he := hB y.val x.val
  rw [top,←Matrix.mulVecLin_apply,←divided_exact B x,dotProduct_smul,smul_eq_mul,
    Int.cast_mul,Int.cast_natCast] at he
  have hpK : (p:K)≠0 := Nat.cast_ne_zero.mpr hp'.out.ne_zero
  rw [rows_value]
  refine ⟨d,y.val ⬝ᵥ divide B x,by simpa using hn,?_,?_⟩
  · rw [Int.cast_natCast]
    apply mul_left_cancel₀ hpK
    linear_combination he
  · rw [Int.cast_natCast,mul_div_cancel₀ _ hn]

/-- The explicit nonlinear contribution is what remains after subtracting
the abelian middle pairing from the full inverse. -/
theorem rows_compare (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0)
    (hd : ¬p ∣ d) (hB : ∀ x y : Source p, (d:K)*top K t x y = ((x ⬝ᵥ B.mulVec y:ℤ):K))
    (hs : B.transpose=B) (x y : lattice p B) :
    Reduces ((p:K)*InversePairing.basePairing (values (projectIntegral p x.val))
      (values (projectIntegral p y.val)) + centralTerm hp t ψ hψ x.val y.val) (rows p d B x y) := by
  have h := InversePairing.inverse_formula hp t ψ hψ (castDiv K x.val) (castDiv K y.val)
    (cast_sum x.val) (cast_sum y.val)
  rw [cast_project,cast_project] at h
  rw [rows_symmetric hs]
  have hr := rows_reduction hd hB y x
  rw [h] at hr
  exact hr

end
end Heisenberg.GraphRows
