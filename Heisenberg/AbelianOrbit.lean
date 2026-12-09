import Heisenberg.AbelianResidue
import Heisenberg.AbelianPairing
import Mathlib.Algebra.BigOperators.Field

namespace Heisenberg.AbelianPairing

open CyclotomicTrace Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

abbrev Div (p : ℕ) [Fact p.Prime] := Lattice.DivZero (Plane p)

def coord (z v : Plane p) := z.1*v.1+z.2*v.2

noncomputable def coeffAt (c : Div p) (z : Plane p) (j : ℕ) := (numerator c (coord z)).coeff (j+1)

noncomputable def mom (c : Div p) (z : Plane p) (j : ℕ) : ZMod p := (coeffAt c z j : ZMod p)

noncomputable def fourier (ψ : AddChar (ZMod p) K) (c : Div p) (z : Plane p) :=
  ∑ v, (c.val v : K)*ψ (coord z v)

noncomputable def term (ψ : AddChar (ZMod p) K) (c d : Div p) (z : Plane p) :=
  fourier ψ c z * fourier ψ d z / AbelianValuation.eigenvalue (ψ 1) z.1 z.2

noncomputable def direction (ψ : AddChar (ZMod p) K) (c d : Div p) (z : Plane p) :=
  orbitSum (fun u => term ψ c d (u*z.1,u*z.2))

omit [CharZero K] in
private theorem eval_mom (ψ : AddChar (ZMod p) K) (c : Div p) (z : Plane p) (u : ZMod p) :
    fourier ψ c (u*z.1,u*z.2) =
    ∑ i ∈ Finset.range p, (coeffAt c z i : K)*(ψ u-1)^(i+1) := by
  let f := numerator c (coord z)
  have hs : f.eval₂ (Int.castRingHom K) (ψ u-1) = fourier ψ c (u*z.1,u*z.2) := by
    rw [show f = numerator c (coord z) from rfl,numerator_eval]
    apply Finset.sum_congr rfl
    intro v _
    rw [← ψ.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]
    congr 2
    simp [coord]; ring
  have hcoeff (i : ℕ) (hi : p ≤ i) : f.coeff i = 0 := by
    have h (v : Plane p) : (coord z v).val.choose i = 0 :=
      Nat.choose_eq_zero_of_lt (lt_of_lt_of_le (coord z v).val_lt hi)
    simp [f,numerator_coeff,h]
  have hdeg : f.natDegree ≤ p := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    exact fun i hi => hcoeff i hi.le
  rw [←hs,eval₂_eq_sum_range]
  have hh := Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg))
    (f := fun i => (f.coeff i:K)*(ψ u-1)^i)
    (fun i _ hi => by
      have hlt := Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)
      dsimp only
      rw [coeff_eq_zero_of_natDegree_lt hlt,Int.cast_zero,zero_mul])
  change (∑ i ∈ Finset.range (f.natDegree+1), (f.coeff i:K)*(ψ u-1)^i) = _
  rw [hh,Finset.sum_range_succ']
  simp [f,numerator_constant,coeffAt]

omit [CharZero K] in
theorem eigenvalue_dilate (ψ : AddChar (ZMod p) K) (z : Plane p) (u : ZMod p) :
    AbelianValuation.eigenvalue (ψ 1) (u*z.1) (u*z.2) =
    AbelianValuation.eigenvalue (ψ u) z.1 z.2 := by
  have h (a b : ZMod p) : ψ a ^ b.val = ψ (b*a) := by
    rw [← ψ.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]
  simp [AbelianValuation.eigenvalue,AbelianValuation.directions,Fin.sum_univ_succ,h,
    mul_comm,mul_add,add_mul]

omit [CharZero K] in
theorem direction_expansion (ψ : AddChar (ZMod p) K) (z : Plane p) (c d : Div p) :
    direction ψ c d z =
    ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p,
      ((coeffAt c z i : K)*(coeffAt d z j : K)) *
      orbitEntry ψ (fun u => AbelianValuation.eigenvalue (ψ u) z.1 z.2) (i+1+(j+1)) := by
  unfold direction term orbitEntry orbitSum
  simp only [eval_mom,eigenvalue_dilate,Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  rw [pow_add]
  ring

/-- One orbit of order s has zero coefficients above the s-antidiagonal and a
nonzero constant along it. In ordinary directions this constant is −1/(2Q). -/
theorem orbit_reductions (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (z : Plane p) (hz : z≠0) :
    let s := if Q z=0 then 6 else 2
    ∃ r : ℕ → ZMod p,
      (∀ i, Reduces (orbitEntry ψ (fun u => AbelianValuation.eigenvalue (ψ u) z.1 z.2) (i+2)) (r i)) ∧
      (∀ i, s < i+2 → r i = 0) ∧ r (s-2) ≠ 0 ∧
      (Q z ≠ 0 → r 0 = -1/(2*Q z)) := by
  intro s
  let D := fun u => AbelianValuation.eigenvalue (ψ u) z.1 z.2
  obtain ⟨n,hn,hI,⟨k,hk,hres,hm⟩,hH⟩ :=
    abelian_orbit_shape hp z.1 z.2 (fun h => hz (Prod.ext h.1 h.2)) ψ hψ
  have hex (i : ℕ) : ∃ a : ZMod p, Reduces (orbitEntry ψ D (i+2)) a := by
    obtain ⟨c,hc⟩ := hI (i+2) (by omega)
    exact ⟨(c:ZMod p)/n,n,c,hn,hc,mul_div_cancel₀ _ hn⟩
  choose r hr using hex
  have hs : s=6 ∨ s=2 := by unfold s; split <;> simp
  have mid : r (s-2) = (k:ZMod p)/n := by
    apply (hr _).unique
    refine ⟨n,k,hn,?_,mul_div_cancel₀ _ hn⟩
    rw [Nat.sub_add_cancel (show 2≤s by omega)]
    exact hm
  refine ⟨r,hr,?_,by rw [mid]; exact div_ne_zero hk hn,?_⟩
  · intro i hi
    obtain ⟨c,hc⟩ := hH (i+2) hi
    apply (hr i).unique
    refine ⟨n,(p:ℤ)*c,hn,?_,by simp⟩
    rw [Int.cast_mul,Int.cast_natCast]
    exact hc
  · intro hq
    have e : s=2 := if_neg hq
    rw [e] at mid
    rw [show r 0=(k:ZMod p)/n from mid]
    apply (div_eq_div_iff hn (mul_ne_zero (two_ne hp) hq)).mpr
    rw [mul_comm]
    simpa using hres hq

/-- Reduction of the actual inverse orbit to the finite Hankel pairing on
positive moments. The two integral inputs are independently arbitrary. -/
theorem direction_reduction (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (z : Plane p) (hz : z≠0) (d : ℕ) (hd : d≤p)
    (horder : (if Q z=0 then 6 else 2) = d+1) :
    ∃ r : ℕ → ZMod p, r (d-1) ≠ 0 ∧ (∀ i, d ≤ i → r i=0) ∧
      (Q z ≠ 0 → r 0 = -1/(2*Q z)) ∧
      ∀ v w : Div p, Reduces (direction ψ v w z)
        (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d, mom v z i*mom w z j*r (i+j)) := by
  obtain ⟨r,hr,hup,hmid,hr0⟩ := orbit_reductions hp ψ hψ z hz
  rw [horder] at hup hmid
  have zero (i : ℕ) (hi : d ≤ i) : r i=0 := hup i (by omega)
  refine ⟨r,by rwa [show d+1-2=d-1 by omega] at hmid,zero,hr0,?_⟩
  intro v w
  rw [direction_expansion]
  have eq : (∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, mom v z i*mom w z j*r (i+j)) =
      ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d, mom v z i*mom w z j*r (i+j) := by
    symm
    rw [Finset.sum_subset (Finset.range_mono hd) (f := fun i =>
      ∑ j ∈ Finset.range d, mom v z i*mom w z j*r (i+j)) (by
        intro i _ hi
        have h := Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)
        apply Finset.sum_eq_zero
        intro j _
        rw [zero (i+j) (by omega),mul_zero])]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_subset (Finset.range_mono hd)
    intro j _ hj
    have h := Nat.le_of_not_lt (mt Finset.mem_range.mpr hj)
    rw [zero _ (by omega),mul_zero]
  rw [←eq]
  apply Reduces.sum
  intro i _
  apply Reduces.sum
  intro j _
  rw [show i+1+(j+1)=i+j+2 by omega]
  exact ((Reduces.int _).mul (Reduces.int _)).mul (hr _)

end Heisenberg.AbelianPairing
