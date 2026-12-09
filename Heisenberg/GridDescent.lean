import Heisenberg.GridPolynomial

/-!
# Descent from the universal polynomial to the integral determinant

Everything here takes place over the ground local domain. Neither Hensel's
lemma nor a splitting field in the residue of this domain is needed.
-/

namespace Heisenberg.ScaledGrid

open Polynomial IsLocalRing TreeProduct

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Algebra (ZMod p) (ResidueField R)]

theorem normalized_determinant (t : ZMod p) (h : R) (hρ : residue R h = 0)
    (hz : (1+h^2)^p=1) (hne : 1+h^2≠1) :
    ∃ A : Mat p R,
      (-centralMatrix (1+h^2) t 1) * evaluation p h = evaluation p h * (h^2 • A) ∧
      (-centralMatrix (1+h^2) t 1).det = (h^2)^p * A.det := by
  obtain ⟨A,hV,hA,_⟩ := normalized_matrix hρ hz hne t
  refine ⟨A,hA,?_⟩
  have e := congrArg Matrix.det hA
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_smul,ZMod.card,mul_comm _ (evaluation p h).det] at e
  exact mul_left_cancel₀ hV e

/-- Identity of the actual normalized determinant with the chosen universal
polynomial, up to the cleared scalar 20160 raised to the rank. -/
theorem determinant_specialization (hp11 : 11≤p) (t : ZMod p) (h : R) (hρ : residue R h = 0)
    (hz : (1+h^2)^p=1) (hne : 1+h^2≠1) (A : Mat p R)
    (hA : (-centralMatrix (1+h^2) t 1) * evaluation p h = evaluation p h * (h^2 • A)) :
    ∃ f : (ZMod p)[X] →+* Jet h 7, f X = reduce h 7 h ∧
      reduce h 7 ((20160:R)^p*A.det) = f (centerPolynomial t) := by
  have hh : h ≠ 0 := by rintro rfl; simp at hne
  have hu := factorial_units (R:=R) hp11
  obtain ⟨v,hv⟩ := integral_center t hu
  have hc := (nodes_tenth hp11 h hz hne _ (reduce_pow h 10)).2
  have hcut : (reduce h 9 h)^(p-1)=0 := pow_eq_zero_of_le (by omega) (reduce_pow h 9)
  have hact := specialized_action h hz hne t A hA _ hcut
  obtain ⟨V,hV⟩ := order_seven_similarity hu t hh hρ hc v hv A hact
  let ρ := jetResidue h hρ (by decide : 0<7)
  haveI : Nontrivial (Jet h 7) := ⟨⟨0,1,fun eq => zero_ne_one
    (by simpa only [map_zero,map_one] using congrArg ρ eq : (0:ResidueField R)=1)⟩⟩
  haveI : CharP (Jet h 7) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by rw [←map_natCast (lowerPrecision h (by decide : 7≤10)),hc,map_zero])
  let φ := ZMod.castHom (dvd_refl p) (Jet h 7)
  let f := eval₂RingHom φ (reduce h 7 h)
  have hf : f X = reduce h 7 h := eval₂_X _ _
  have hfv : f (C ((1-2*t)/6)) = reduce h 7 v := by
    rw [show f (C ((1-2*t)/6))=φ ((1-2*t)/6) from eval₂_C _ _]
    exact (center_specialize hp11 t φ _ v hv).symm
  refine ⟨f,hf,?_⟩
  have e := congrArg Matrix.det hV
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_smul,ZMod.card,mul_comm _ (V:Mat p (Jet h 7)).det] at e
  rw [center_polynomial_map hp11,hf,hfv,map_mul,map_pow,map_ofNat,RingHom.map_det]
  exact (Matrix.isUnits_det_units V).mul_left_cancel e

theorem lift_polynomial_order {h : R} (hρ : residue R h = 0) (f : (ZMod p)[X] →+* Jet h 7)
    (hf : f X=reduce h 7 h) (z : R) {j : ℕ} (hj : j<7)
    (Q : (ZMod p)[X]) (hQ : Q.coeff 0 ≠ 0) (he : reduce h 7 z = f (X^j*Q)) :
    ∃ u : R, IsUnit u ∧ z=h^j*u := by
  have hd : X ∣ Q-C (Q.coeff 0) := by rw [X_dvd_iff,coeff_sub,coeff_C_zero,sub_self]
  obtain ⟨P,hP⟩ := hd
  let ρ := jetResidue h hρ (by decide : 0<7)
  have hb : ρ (reduce h 7 h) = 0 := hρ
  have hn : ρ (f Q) ≠ 0 := by
    have e := congrArg (ρ.comp f) hP
    simp only [RingHom.comp_apply,map_sub,map_mul,hf,hb,zero_mul] at e
    rw [sub_eq_zero.mp e]
    exact (((hQ.isUnit.map C).map f).map ρ).ne_zero
  apply power_from_jet hρ hj z (f Q) hn
  rw [he,map_mul,map_pow,hf]

theorem remove_scaling {a b x : R} (ha : IsUnit a) (e : ∃ u : R, IsUnit u ∧ a*b=x*u) :
    ∃ u : R, IsUnit u ∧ b=x*u := by
  obtain ⟨u,hu,he⟩ := e
  obtain ⟨v,rfl⟩ := ha
  refine ⟨u*(↑v⁻¹:R),hu.mul v⁻¹.isUnit,?_⟩
  rw [←mul_assoc,←he,mul_comm (v:R) b,mul_assoc,Units.mul_inv,mul_one]

/-- A leading-power computation in the prime-field polynomial ring is
sufficient for the exact central determinant in the original local domain. -/
theorem central_determinant_of_polynomial (hp11 : 11≤p) (t : ZMod p)
    (h : R) (hρ : residue R h = 0) (hz : (1+h^2)^p=1) (hne : 1+h^2≠1)
    {j : ℕ} (hj : j<7) (hpol : ∃ Q : (ZMod p)[X], centerPolynomial t=X^j*Q ∧ Q.coeff 0 ≠ 0) :
    ∃ u : R, IsUnit u ∧ (centralMatrix (1+h^2) t 1).det = h^(2*p+j)*u := by
  obtain ⟨A,hA,hd⟩ := normalized_determinant t h hρ hz hne
  obtain ⟨f,hf,e⟩ := determinant_specialization hp11 t h hρ hz hne A hA
  obtain ⟨Q,he,hQ⟩ := hpol
  rw [he] at e
  have ez := lift_polynomial_order hρ f hf _ hj Q hQ e
  have hu := unit20160 (factorial_units (R:=R) hp11)
  obtain ⟨u,hu,he⟩ := remove_scaling (hu.pow p) ez
  rw [Matrix.det_neg,ZMod.card,he,←mul_assoc,←pow_mul,←pow_add] at hd
  exact remove_scaling (isUnit_one.neg.pow p) ⟨u,hu,hd⟩

end Heisenberg.ScaledGrid
