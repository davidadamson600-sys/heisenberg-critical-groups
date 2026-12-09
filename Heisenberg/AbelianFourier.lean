import Heisenberg.AbelianOrbit
import Heisenberg.InversePairing

namespace Heisenberg.AbelianPairing

open Fourier InversePairing

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

/-- Extension of coefficients for an integral degree-zero divisor on the plane. -/
def values (c : Div p) (x y : ZMod p) : K := (c.val (x,y):K)

theorem values_sum (c : Div p) : (∑ x, ∑ y, values (K:=K) c x y) = 0 := by
  have h : ∑ w, c.val w = 0 := c.property
  rw [Fintype.sum_prod_type] at h
  simpa [values] using congrArg (Int.castRingHom K) h

/-- Reversal accounts for the involution in a bilinear Fourier pairing. -/
def reverse (c : Div p) : Div p :=
  ⟨fun v => c.val (-v), by
    change ∑ v, c.val (-v) = 0
    exact (Equiv.sum_comp (Equiv.neg (Plane p)) c.val).trans c.property⟩

theorem reverse_reverse (c : Div p) : reverse (reverse c) = c := by
  apply Subtype.ext
  ext v
  simp [reverse]

def transform (ψ : AddChar (ZMod p) K) (f : ZMod p → ZMod p → K) (z : Plane p) : K :=
  synth ψ (fun x => synth ψ (f x) z.2) z.1

omit [CharZero K] in
theorem transform_eq (ψ : AddChar (ZMod p) K) (f : ZMod p → ZMod p → K) (z : Plane p) :
    transform ψ f z = ∑ x, ∑ y, ψ (coord z (x,y))*f x y := by
  simp [transform,synth,coord,AddChar.map_add_eq_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]

omit [CharZero K] in
theorem fourier_eq (ψ : AddChar (ZMod p) K) (c : Div p) (z : Plane p) :
    fourier ψ c z = transform ψ (values c) z := by
  rw [transform_eq]
  simp [fourier,Fintype.sum_prod_type,values,mul_comm]

theorem transform_pairing (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0)
    (f g : ZMod p → ZMod p → K) :
    ∑ z, transform ψ f z * transform ψ g z =
      (p:K)^2 * ∑ x, ∑ y, f x y * g (-x) (-y) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [transform]
  simp_rw [parseval ψ hψ]
  rw [←Finset.mul_sum,Finset.sum_comm]
  simp_rw [parseval ψ hψ]
  rw [← Finset.mul_sum, pow_two,mul_assoc]

theorem base_symmetric (hp : 5≤p) (q r : ZMod p → ZMod p → K) :
    (∑ x, ∑ y, baseLap q x y * r x y) = ∑ x, ∑ y, q x y * baseLap r x y := by
  let Q' (v : Vertex p) := q v.1 v.2.1
  let R' (v : Vertex p) := r v.1 v.2.1
  let L := scalarLap (k:=K) (0:ZMod p)
  have hs : (∑ v, L.mulVec Q' v * R' v) = ∑ v, Q' v * L.mulVec R' v := by
    simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show L j i = L i j from scalar_symm _ _ _]
    ring
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=K) |>.mpr (Fact.out : p.Prime).ne_zero)
  simpa only [L,Q',R',lift_lap hp,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
    ZMod.card,nsmul_eq_mul,← Finset.mul_sum] using hs

theorem transform_baseLap (hp : 5≤p) (ψ : AddChar (ZMod p) K)
    (q : ZMod p → ZMod p → K) (z : Plane p) :
    transform ψ (baseLap q) z =
      -AbelianValuation.eigenvalue (ψ 1) z.1 z.2 * transform ψ q z := by
  let chi (x y : ZMod p) := ψ (coord z (x,y))
  have he (x y : ZMod p) : baseLap chi x y =
      -AbelianValuation.eigenvalue (ψ 1) z.1 z.2 * chi x y :=
    (lift_lap hp (0:ZMod p) chi (x,y,0)).symm.trans
      (AbelianValuation.graph_character_action hp 0 z.1 z.2 ψ (x,y,0))
  rw [transform_eq,transform_eq]
  change (∑ x, ∑ y, chi x y * baseLap q x y) = _
  rw [←base_symmetric hp chi q]
  simp only [he,Finset.mul_sum,mul_assoc,chi]

theorem eigenvalue_ne (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (z : Plane p) (hz : z≠0) :
    AbelianValuation.eigenvalue (ψ 1) z.1 z.2 ≠ 0 := by
  intro h
  let f (v : Vertex p) := ψ (z.1*v.1+z.2*v.2.1)
  have hker : (scalarLap (0:ZMod p)).mulVec f = 0 := by
    funext v
    simpa [f,h] using AbelianValuation.graph_character_action hp 0 z.1 z.2 ψ v
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp hψ
  have hval (x y : ZMod p) : ψ (z.1*x+z.2*y) = 1 := by
    simpa [f,origin] using kernel_constant hp 0 f hker (x,y,0)
  by_cases h₁ : z.1=0
  · have h₂ : z.2≠0 := fun e => hz (Prod.ext h₁ e)
    exact ha (by simpa [mul_div_cancel₀ a h₂] using hval 0 (a/z.2))
  · exact ha (by simpa [mul_div_cancel₀ a h₁] using hval (a/z.1) 0)

theorem fourier_zero (ψ : AddChar (ZMod p) K) (c : Div p) : fourier ψ c 0 = 0 := by
  rw [fourier_eq,transform_eq]
  simpa [coord] using values_sum (K:=K) c

omit [CharZero K] in
theorem term_zero (ψ : AddChar (ZMod p) K) (c d : Div p) : term ψ c d 0 = 0 := by
  have he : AbelianValuation.eigenvalue (ψ 1) (0:ZMod p) 0=0 := by
    simp [AbelianValuation.eigenvalue,AbelianValuation.directions,Fin.sum_univ_succ]
    <;> ring
  exact (show _ / AbelianValuation.eigenvalue (ψ 1) (0:ZMod p) 0 = 0 from by rw [he,div_zero])

/-- Explicit inverse formula on the actual pinned abelian Laplacian. The
negative sign comes from using adjacency minus degree in the orbit terms. -/
theorem plane_inverse_formula (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (c d : Div p) :
    (∑ z, term ψ c d z) = -((p:K)^2 * basePairing (values (reverse c)) (values d)) := by
  let q := basePotential (values (K:=K) d)
  have hq : baseLap q = values d := (abelian_inverse_spec hp _ (values_sum d)).2
  have ht (z : Plane p) : term ψ c d z = -(transform ψ (values c) z * transform ψ q z) := by
    by_cases hz : z=0
    · subst z; rw [term_zero,←fourier_eq,fourier_zero,zero_mul,neg_zero]
    unfold term
    rw [fourier_eq,fourier_eq,←hq,transform_baseLap hp]
    apply (div_eq_iff (eigenvalue_ne hp ψ hψ z hz)).mpr
    ring
  simp_rw [ht,Finset.sum_neg_distrib]
  rw [transform_pairing ψ hψ]
  congr 2
  have he := Equiv.sum_comp (Equiv.neg (Plane p)) (fun v : Plane p =>
    values c v.1 v.2 * q (-v.1) (-v.2))
  simpa [basePairing,values,reverse,Fintype.sum_prod_type,q] using he.symm

end Heisenberg.AbelianPairing
