import Heisenberg.GridComparison
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Descent of the determinant calculation through an auxiliary polynomial

The input to the centered determinant lies in a polynomial ring over the
prime field. Its initial coefficient can therefore be tested after extending
the field and truncating modulo X⁷, then used over the original integral
domain. No extension of that domain or of its lattice is needed.
-/

namespace Heisenberg.ScaledGrid

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime] {R S F k : Type*} [CommRing R] [CommRing S] [Field F] [Field k]

abbrev PolyJet (k : Type*) [Field k] := Jet (X:k[X]) 7

def atZero (k : Type*) [Field k] : PolyJet k →+* k :=
  Ideal.Quotient.lift _ constantCoeff fun f hf => by
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul,map_pow,show constantCoeff (X:k[X])=0 from coeff_X_zero,zero_pow (by decide : (7:ℕ)≠0),zero_mul]

def constants (k : Type*) [Field k] : k →+* PolyJet k := (reduce X 7).comp C

theorem atZero_constants (k : Type*) [Field k] (x : k) :
    atZero k (constants k x) = x := by
  change constantCoeff (C x) = _
  exact coeff_C_zero

theorem atZero_X (k : Type*) [Field k] : atZero k (reduce X 7 X)=0 := coeff_X_zero

theorem unit_atZero (k : Type*) [Field k] (x : PolyJet k) (hx : atZero k x ≠ 0) :
    IsUnit x := by
  obtain ⟨f,rfl⟩ := (Ideal.Quotient.mk_surjective (I:=cut (X:k[X]) 7)) x
  change constantCoeff f ≠ 0 at hx
  have he : X ∣ f-C (constantCoeff f) := by
    rw [X_dvd_iff,coeff_sub,coeff_C_zero,show constantCoeff f = f.coeff 0 from rfl,sub_self]
  obtain ⟨g,hg⟩ := he
  have hn : IsNilpotent (reduce X 7 (X*g)) := by
    exact ⟨7,by rw [map_mul,mul_pow,reduce_pow,zero_mul]⟩
  change IsUnit (reduce X 7 f)
  rw [eq_add_of_sub_eq' hg,map_add]
  exact hn.isUnit_add_left_of_commute (hx.isUnit.map (constants k)) (Commute.all _ _)

/-- A detected power of X over a splitting field determines the corresponding
power, with a nonzero leading coefficient, over the original field. -/
theorem detect_initial (ι : F →+* k) (P : F[X]) {j : ℕ} (hj : j<7)
    (a : PolyJet k) (ha : IsUnit a)
    (hP : reduce X 7 (P.map ι) = (reduce X 7 X)^j*a) :
    ∃ Q : F[X], P=X^j*Q ∧ Q.coeff 0 ≠ 0 := by
  obtain ⟨g,rfl⟩ := (Ideal.Quotient.mk_surjective (I:=cut (X:k[X]) 7)) a
  have hg : g.coeff 0 ≠ 0 := (ha.map (atZero k)).ne_zero
  change reduce X 7 (P.map ι) = (reduce X 7 X)^j*reduce X 7 g at hP
  rw [←map_pow,←map_mul,reduce_eq,X_pow_dvd_iff] at hP
  have hd : X^j ∣ P := by
    rw [X_pow_dvd_iff]
    intro i hi
    have he := hP i (hi.trans hj)
    rw [coeff_sub,coeff_map,coeff_X_pow_mul',if_neg (not_le.mpr hi),sub_zero] at he
    exact ι.injective (he.trans (map_zero ι).symm)
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨Q,hQ,?_⟩
  have he := hP j hj
  rw [coeff_sub,coeff_map,hQ,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
      coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self] at he
  intro hz
  rw [hz,map_zero,zero_sub,neg_eq_zero] at he
  exact hg he

theorem factorial_prime (hp11 : 11≤p) : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:ZMod p) := by
  intro i hi
  rw [isUnit_iff_ne_zero,Ne,ZMod.natCast_zmod_eq_zero_iff_dvd,hp.out.dvd_factorial]
  omega

def centerPolynomial (t : ZMod p) : (ZMod p)[X] :=
  (centeredSeries p X (C ((1-2*t)/6))).det

theorem center_polynomial_map (hp11 : 11 ≤ p) (t : ZMod p) (f : (ZMod p)[X] →+* R) :
    f (centerPolynomial t) = (centeredSeries p (f X) (f (C ((1-2*t)/6)))).det := by
  rw [centerPolynomial,RingHom.map_det]
  change (f.mapMatrix (centeredSeries p X (C ((1-2*t)/6)))).det = _
  rw [centeredSeries_map p _ (map_factorial_units C (factorial_prime hp11))]

theorem detect_center [Algebra (ZMod p) k] (hp11 : 11 ≤ p) (t : ZMod p)
    {j : ℕ} (hj : j<7) (a : PolyJet k) (ha : IsUnit a)
    (hP : (centeredSeries p (reduce X 7 X)
          (constants k ((1-2*algebraMap (ZMod p) k t)/6))).det = (reduce X 7 X)^j*a) :
    ∃ Q : (ZMod p)[X], centerPolynomial t = X^j*Q ∧ Q.coeff 0 ≠ 0 := by
  let ι := algebraMap (ZMod p) k
  let f := (reduce (X:k[X]) 7).comp (Polynomial.mapRingHom ι)
  apply detect_initial ι _ hj a ha
  change f (centerPolynomial t) = _
  rw [center_polynomial_map hp11]
  have hx : f X = reduce X 7 X := by simp [f]
  have hv : f (C ((1-2*t)/6)) = constants k ((1-2*ι t)/6) := by
    simp [f,constants,map_div₀,map_ofNat]
  rw [hx,hv]
  exact hP

end

end Heisenberg.ScaledGrid
