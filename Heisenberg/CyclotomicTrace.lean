import Heisenberg.Fourier
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.GeomSum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum

namespace Heisenberg.CyclotomicTrace

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime] {K R : Type*} [Field K] [CharZero K] [CommRing R]

/-- Sum over the nontrivial conjugate characters, on their values indexed by the central character. -/
noncomputable def orbitSum (f : ZMod p → K) : K := ∑ a ∈ Finset.univ.erase 0, f a

/-- Trace formula for an integral power-basis polynomial. Its reduction modulo p is minus
the augmentation, and it is p-divisible when the augmentation vanishes. -/
theorem trace_polynomial (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0)
    (ι : R →+* K) (f : R[X]) :
    orbitSum (fun a => f.eval₂ ι (ψ a)) =
      ι ((p:R) * (∑ i ∈ range (f.natDegree+1), if p ∣ i then f.coeff i else 0) - f.eval 1) := by
  classical
  have hm (i : ℕ) : (∑ a : ZMod p, ψ a ^ i) = if p ∣ i then (p:K) else 0 := by
    have hh (a : ZMod p) : ψ a ^ i = ψ ((i : ZMod p)*a) := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    simp_rw [hh]
    simpa [ZMod.natCast_zmod_eq_zero_iff_dvd] using Fourier.orthogonality ψ hψ (i : ZMod p)
  have hfull : (∑ a : ZMod p, f.eval₂ ι (ψ a)) =
      ι ((p:R) * (∑ i ∈ range (f.natDegree+1), if p ∣ i then f.coeff i else 0)) := by
    simp_rw [Polynomial.eval₂_eq_sum_range]
    rw [Finset.sum_comm, map_mul, map_sum, map_natCast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, hm]
    split_ifs <;> simp [mul_comm]
  have he := Finset.sum_erase_add (s := (univ : Finset (ZMod p)))
    (fun a => f.eval₂ ι (ψ a)) (Finset.mem_univ 0)
  rw [hfull] at he
  simp only [AddChar.map_zero_eq_one, Polynomial.eval₂_at_one] at he
  rw [map_sub]
  exact eq_sub_of_add_eq he

/-- The congruence on p-integral elements, with an explicit multiple of p in the base ring. -/
theorem trace_residue (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0) (ι : R →+* K) (f : R[X]) :
    ∃ b : R, orbitSum (fun a => f.eval₂ ι (ψ a)) =
      ι (((p:R)-1) * f.eval 1 + (p:R)*b) := by
  refine ⟨(∑ i ∈ range (f.natDegree+1), if p ∣ i then f.coeff i else 0) - f.eval 1, ?_⟩
  rw [trace_polynomial ψ hψ]
  congr 1
  ring

theorem trace_multiple_uniformizer (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0)
    (ι : R →+* K) (f : R[X]) :
    ∃ b : R, orbitSum (fun a => (ψ a - 1)*f.eval₂ ι (ψ a)) = ι ((p:R)*b) := by
  obtain ⟨b,h⟩ := trace_residue ψ hψ ι ((X-1)*f)
  exact ⟨b, by simpa using h⟩

private theorem fresh (u : (ZMod p)[X]) : (u+1)^p = u^p+1 := by
  rw [add_pow, Finset.sum_range_succ]
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one]
  rw [add_comm]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hj₀
    have hd := (Fact.out : p.Prime).dvd_choose_self hj₀ (Finset.mem_range.mp hj)
    have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    have hz' : ((p.choose j : ℕ) : (ZMod p)[X]) = 0 := by
      simpa using congrArg (C : ZMod p →+* (ZMod p)[X]) hz
    simp [hz']
  · simp [(Fact.out : p.Prime).pos]

/-- The prime cyclotomic polynomial differs from (X−1)^(p−1) by p times
an integer polynomial whose augmentation is one. -/
theorem eisenstein_shape (p : ℕ) [hp : Fact p.Prime] :
    ∃ B : ℤ[X], (∑ i ∈ range p, X^i : ℤ[X]) =
      (X-1)^(p-1) + C (p:ℤ)*(1+(X-1)*B) := by
  let S : ℤ[X] := ∑ i ∈ range p, X^i
  let U : ℤ[X] := S-(X-1)^(p-1)
  have hchar : (∑ i ∈ range p, X^i : (ZMod p)[X]) = (X-1)^(p-1) := by
    apply mul_right_cancel₀ (show (X-1 : (ZMod p)[X]) ≠ 0 by simpa using (X_sub_C_ne_zero (1 : ZMod p)))
    rw [geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    have hf := fresh (p := p) (X-1)
    simp only [sub_add_cancel] at hf
    rw [hf,add_sub_cancel_right]
  have hmap : U.map (Int.castRingHom (ZMod p)) = 0 := by
    simp [U,S,Polynomial.map_sum,hchar]
  have hdiv : C (p : ℤ) ∣ U := (C_dvd_iff_dvd_coeff _ _).mpr (fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      simpa using congrArg (fun f : (ZMod p)[X] => f.coeff i) hmap))
  obtain ⟨G,hG⟩ := hdiv
  have he : (p:ℤ) = (p:ℤ) * G.eval 1 := by
    have h := congrArg (Polynomial.eval 1) hG
    simpa [U,S,Polynomial.eval_finset_sum, Nat.sub_ne_zero_of_lt hp.out.one_lt] using h
  have hg : G.eval 1 = 1 := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.out.ne_zero) (by simpa using he.symm)
  have hgdiv : X - C (1:ℤ) ∣ G-1 := dvd_iff_isRoot.mpr (by simp [IsRoot.def,hg])
  obtain ⟨B,hB⟩ := hgdiv
  rw [C_1] at hB
  have hb : G = 1+(X-1)*B := by linear_combination hB
  refine ⟨B,?_⟩
  rw [← hb]
  exact (eq_add_of_sub_eq' hG)

/-- A single integer-polynomial construction clears the largest relevant power of the
uniformizer simultaneously at every nontrivial p-th root. -/
theorem ramification_witness (p : ℕ) [Fact p.Prime] {D : Type*} [CommRing D] (ι : R →+* D) :
    ∃ U : R[X], ∀ z : D, (∑ i ∈ range p, z^i) = 0 →
      (p:D) = U.eval₂ ι z * (z-1)^(p-1) := by
  obtain ⟨B,hB⟩ := eisenstein_shape p
  let b := B.map (Int.castRingHom R)
  let a : R[X] := (X-1)*(-b)
  let e := p-1
  refine ⟨C (p:R)*(-b)^e - ∑ j ∈ range e, a^j, ?_⟩
  intro z hz
  let E := eval₂RingHom ι z
  have hb : (∑ i ∈ range p, X^i : R[X]) = (X-1)^e+C (p:R)*(1+(X-1)*b) := by
    simpa [b,e,Polynomial.map_sum] using congrArg (Polynomial.map (Int.castRingHom R)) hB
  have ex : E X = z := by simp [E]
  have ec (r : R) : E (C r) = ι r := by simp [E]
  have hev := congrArg E hb
  simp only [map_sum, map_pow, map_add, map_mul, map_one, map_sub, ex,
    ec, map_natCast, hz] at hev
  have hrel : (E a - 1)*(p:D) = (z-1)^e := by
    dsimp only [a]
    rw [map_mul, map_sub, map_one, ex, map_neg]
    linear_combination hev
  have htel : ((E a)^e-1)*(p:D) = (∑ j ∈ range e, (E a)^j)*(z-1)^e := by
    rw [← geom_sum_mul, mul_assoc, hrel]
  change (p:D) = E _ * (z-1)^e
  simp only [map_sub, map_mul, map_pow, map_neg, map_sum, ec, map_natCast]
  have ha : (E a)^e = (z-1)^e*(-E b)^e := by
    dsimp only [a]
    rw [map_mul, map_sub, map_neg, map_one, ex, mul_pow]
  rw [ha] at htel
  linear_combination -htel

private theorem char_ne_one (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0) {u : ZMod p}
    (hu : u ≠ 0) : ψ u ≠ 1 := by
  intro hu₁
  have h (v : ZMod p) : ψ (u*v) = 1 := by
    simpa [nsmul_eq_mul,mul_comm,hu₁] using ψ.map_nsmul_eq_pow v.val u
  have hz := Fourier.orthogonality ψ hψ u
  simp [hu,h] at hz
  exact (Fact.out : p.Prime).ne_zero hz

/-- The orbit trace stays integral after dividing a polynomial by up to p−2 powers
of the uniformizer. The witness lies in the coefficient ring itself. -/
theorem trace_inverse_uniformizer (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0)
    (ι : R →+* K) (f : R[X]) (m : ℕ) (hm : m < p-1) :
    ∃ b : R, orbitSum (fun u => f.eval₂ ι (ψ u) / (ψ u-1)^m) = ι b := by
  classical
  obtain ⟨U,hU⟩ := ramification_witness p ι
  let H : R[X] := (X-1)^(p-1-m)*U*f
  have h₀ : H.eval 1 = 0 := by simp [H,Nat.sub_ne_zero_of_lt hm]
  let b := ∑ i ∈ range (H.natDegree+1), if p ∣ i then H.coeff i else 0
  refine ⟨b, ?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:K) ≠ 0)
  have traceH : orbitSum (fun u => H.eval₂ ι (ψ u)) = (p:K)*ι b := by
    simpa only [b,h₀,sub_zero,map_mul,map_natCast] using trace_polynomial ψ hψ ι H
  rw [← traceH]
  unfold orbitSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hπ := sub_ne_zero.mpr (char_ne_one ψ hψ (Finset.mem_erase.mp hu).1)
  have hz : ψ u ^ p = 1 := by
    simp [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hs : (∑ i ∈ range p, ψ u ^ i) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hπ
    rw [geom_sum_mul,hz,sub_self]
  rw [hU _ hs]
  simp only [H, eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_one]
  have he : p-1 = (p-1-m)+m := by omega
  conv_lhs => rw [he,pow_add]
  field_simp
  ring

end Heisenberg.CyclotomicTrace
