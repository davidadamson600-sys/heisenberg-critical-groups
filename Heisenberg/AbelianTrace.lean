import Heisenberg.AbelianOperators
import Heisenberg.TreeProduct

namespace Heisenberg.AbelianPairing

open GraphPairings Symbol Fourier InversePairing TreeProduct Matrix

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem represented_entry (ψ : AddChar (ZMod p) K) (x : Source p) (s i r : ZMod p) :
    LinearMap.toMatrix' (represented (dilate ψ s) false x) r (i+r) =
      raw ψ (castDiv K x) (-(s*r)) (-s) i := by
  simp only [LinearMap.toMatrix'_apply,represented,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.sum_apply,Pi.smul_apply,Bool.false_eq_true,if_false,vertex_action,
    Fintype.sum_prod_type]
  simp only [zsmul_eq_mul]
  rw [Finset.sum_eq_single i]
  · change _ = ∑ z, ψ (z*(-(-s))) * ∑ y, ψ (y * -(-(s*r))) * castDiv K x (i,y,z)
    simp only [Finset.mul_sum,neg_neg]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro y _
    rw [if_pos (add_comm r i),mul_one,←mul_assoc,←AddChar.map_add_eq_mul]
    change (spread x (i,y,z):K) * ψ (s*(z+r*y)) = _ * (spread x (i,y,z):K)
    rw [mul_comm,show s*(z+r*y)=z*s+y*(s*r) by ring]
  · intro j _ h
    have hne : r+j≠i+r := by rwa [add_comm r j,ne_eq,add_left_inj]
    simp [hne]
  · simp

omit [CharZero K] in
theorem represented_star_entry (ψ : AddChar (ZMod p) K) (y : Source p) (s i r : ZMod p) :
    LinearMap.toMatrix' (represented (dilate ψ s) true y) (i+r) r =
      raw ψ (castDiv K y) (s*r) s i := by
  simp only [LinearMap.toMatrix'_apply,represented,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.sum_apply,Pi.smul_apply,if_true,vertex_star_action,Fintype.sum_prod_type]
  simp only [zsmul_eq_mul]
  rw [Finset.sum_eq_single i]
  · change _ = ∑ z, ψ (z*(-s)) * ∑ b, ψ (b * -(s*r)) * castDiv K y (i,b,z)
    simp only [Finset.mul_sum,add_sub_cancel_left,if_true,mul_one]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro b _
    rw [←mul_assoc,←AddChar.map_add_eq_mul]
    change (spread y (i,b,z):K) * ψ (s * -(z+r*b)) = _ * (spread y (i,b,z):K)
    rw [mul_comm,show s * -(z+r*b)=z*(-s)+b * -(s*r) by ring]
  · intro j _ h
    have hne : i+r-j≠r := by
      intro he
      apply h
      linear_combination -he
    simp [hne]
  · simp

private theorem block_zero_shift (t : ZMod p) (ψ : AddChar (ZMod p) K) (s : ZMod p) :
    (centralMatrix (dilate ψ s 1) t 1).mulVecLin = blockLin t (dilate ψ 0) (dilate ψ s) := by
  have h1 : dilate (dilate ψ s) 1 = dilate ψ s := by ext; simp [dilate]
  have h0 : dilate ψ 0=0 := by ext; simp [dilate]
  rw [centralMatrix_action,h1,h0]

theorem central_matrix_unit (hp : 5≤p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (s : ZMod p) (hs : s≠0) : IsUnit (centralMatrix (dilate ψ s 1) t 1).det := by
  let C := centralMatrix (dilate ψ s 1) t 1
  have h : IsUnit C.mulVecLin := by
    rw [show C.mulVecLin=_ from block_zero_shift t ψ s,LinearMap.isUnit_iff_ker_eq_bot]
    exact LinearMap.ker_eq_bot.mpr (block_bijective hp t ψ hψ 0 s hs).1
  rw [←LinearMap.det_toLin']
  exact h.map LinearMap.det

/-- A translated column of the single central inverse solves the block at
horizontal frequency sr. This uses the actual inverse in characteristic zero. -/
theorem solve_as_column (hp : 5≤p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (y : Source p) (s : ZMod p) (hs : s≠0) (i r : ZMod p) :
    solveBlock hp t ψ hψ (s*r) s hs (raw ψ (castDiv K y) (s*r) s) i =
      ((centralMatrix (dilate ψ s 1) t 1)⁻¹ *
        LinearMap.toMatrix' (represented (dilate ψ s) true y)) (i+r) r := by
  let χ := dilate ψ s
  let C := centralMatrix (χ 1) t 1
  let Y := LinearMap.toMatrix' (represented χ true y)
  let Q := C⁻¹ * Y
  let q (j : ZMod p) := Q j r
  have hC : C * Q=Y := by
    dsimp only [Q]
    rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv C (central_matrix_unit hp t ψ hψ s hs),Matrix.one_mul]
  have hq (j : ZMod p) : block t 0 χ q j=Y j r := by
    have he : C.mulVecLin=blockLin t 0 χ := by
      rw [show C.mulVecLin=_ from block_zero_shift t ψ s]
      have h₀ : dilate ψ 0=0 := by ext; simp [dilate]
      rw [h₀]
    change blockLin t 0 χ q j=_
    rw [←he]
    exact congrFun (congrFun hC j) r
  have hχ : dilate ψ (s*r)=dilate χ r := by ext; simp [χ,dilate,mul_assoc]
  let e := LinearEquiv.ofBijective _ (block_bijective hp t ψ hψ (s*r) s hs)
  have he : e (fun j => q (j+r))=raw ψ (castDiv K y) (s*r) s := by
    funext j
    change block t (dilate ψ (s*r)) χ (fun j => q (j+r)) j=_
    rw [hχ,block_shift,hq]
    exact represented_star_entry ψ y s j r
  exact congrFun (e.symm_apply_eq.mpr he.symm) i

/-- The horizontal Fourier sum at the fixed nontrivial central character s
is one matrix trace. The first integral input is unstarred and the second
is starred with the inverse group law. -/
theorem central_orbit_trace (hp : 5≤p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (x y : Source p) (s : ZMod p) (hs : s≠0) :
    (∑ i, ∑ u, raw ψ (castDiv K x) u (-s) i *
      solveBlock hp t ψ hψ (-u) s hs (raw ψ (castDiv K y) (-u) s) i) =
    Matrix.trace ((LinearMap.toMatrix' (represented (dilate ψ s) true y *
      represented (dilate ψ s) false x)) * (centralMatrix (dilate ψ s 1) t 1)⁻¹) := by
  rw [LinearMap.toMatrix'_mul,Matrix.trace_mul_cycle,Matrix.trace_mul_comm]
  rw [Finset.sum_comm,Matrix.trace]
  let e := Equiv.mulLeft₀ (-s) (neg_ne_zero.mpr hs)
  rw [←Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  conv_rhs => rw [←Equiv.sum_comp (Equiv.addRight r)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [show e r= -(s*r) from neg_mul s r,neg_neg,Equiv.coe_addRight]
  rw [represented_entry,solve_as_column hp t ψ hψ y s hs i r]

end Heisenberg.AbelianPairing
