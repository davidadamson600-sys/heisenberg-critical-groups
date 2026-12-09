import Heisenberg.GridOrders
import Heisenberg.GridGenerators

/-!
# Matching the actual central block to the finite oscillator calculation
-/

namespace Heisenberg.ScaledGrid

open IsLocalRing NonlinearPerturbation SpectralLattice TreeProduct

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {R S k : Type*} [CommRing R] [CommRing S] [Field k]

theorem compose_similarity {C A U B : Mat p R} (hU : IsUnit U) (e : C*U=U*A)
    (V : (Mat p R)ˣ) (c : R) (hV : (c • C)*(V:Mat p R)=(V:Mat p R)*B) :
    ∃ W : Mat p R, IsUnit W ∧ (c • A)*W = W*B := by
  obtain ⟨U,rfl⟩ := hU
  let W := (↑U⁻¹:Mat p R)*(V:Mat p R)
  have he : (U:Mat p R)*W=V := by
    rw [show W=(↑U⁻¹:Mat p R)*(V:Mat p R) from rfl,←mul_assoc,Units.mul_inv,one_mul]
  refine ⟨W,U⁻¹.isUnit.mul V.isUnit,?_⟩
  apply U.isUnit.mul_left_cancel
  rw [←mul_assoc,mul_smul_comm,←e,←smul_mul_assoc,mul_assoc,he,hV,←mul_assoc,he]

theorem integral_center (t : ZMod p) (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R)) :
    ∃ v : R, 6*v=1-2*(t.val:R) := by
  have h6 : IsUnit (6:R) := by simpa [Nat.factorial] using hu 3 (by decide)
  exact ⟨Ring.inverse (6:R)*(1-2*(t.val:R)),by rw [←mul_assoc,Ring.mul_inverse_cancel _ h6,one_mul]⟩

theorem center_specialize [Algebra (ZMod p) k] (hp : 11≤p) (t : ZMod p)
    (φ : k →+* S) (π : R →+* S) (v : R) (hv : 6*v = 1-2*(t.val:R)) :
    π v = φ ((1-2*algebraMap (ZMod p) k t)/6) := by
  have h6 : (6:k) ≠ 0 := denominator_ne (k:=k) hp 6 (by decide)
  apply (h6.isUnit.map φ).mul_left_cancel
  rw [←map_mul φ,mul_div_cancel₀ _ h6,map_ofNat,←map_ofNat π 6,←map_mul π,hv]
  have ht : φ (algebraMap (ZMod p) k t) = (t.val:S) := by
    rw [←map_natCast φ,←map_natCast (algebraMap (ZMod p) k),ZMod.natCast_zmod_val]
  simp only [map_sub,map_mul,map_one,map_ofNat,map_natCast,ht]

/-- The normalized block, in the lifted oscillator basis, is conjugate modulo
h⁷ to the centered finite jet. The same U works before and after reduction. -/
theorem actual_similarity [IsDomain R] [IsLocalRing R] [Algebra (ZMod p) (ResidueField R)]
    (hp : 11≤p) (t : ZMod p) (h : R) (hρ : residue R h = 0)
    (hz : (1+h^2)^p=1) (hne : 1+h^2≠1) (φ : ResidueField R →+* Jet h 7)
    {C U A : Mat p R}
    (hC : (-centralMatrix (1+h^2) t 1) * evaluation p h = evaluation p h * (h^2 • C))
    (hU : IsUnit U.det) (e : C*U=U*A) :
    ∃ W : Mat p (Jet h 7), IsUnit W ∧
      ((20160:Jet h 7) • A.map (reduce h 7)) * W =
        W * centeredSeries p (reduce h 7 h)
          (φ ((1-2*algebraMap (ZMod p) (ResidueField R) t)/6)) := by
  have hh : h ≠ 0 := by rintro rfl; simp at hne
  have hu := factorial_units (R:=R) hp
  obtain ⟨v,hv⟩ := integral_center t hu
  have hc := (nodes_tenth hp h hz hne _ (reduce_pow h 10)).2
  have hcut : (reduce h 9 h)^(p-1)=0 := pow_eq_zero_of_le (by omega) (reduce_pow h 9)
  have hact := specialized_action h hz hne t C hC _ hcut
  obtain ⟨V,hV⟩ := order_seven_similarity hu t hh hρ hc v hv C hact
  rw [center_specialize hp t φ _ v hv] at hV
  let F := RingHom.mapMatrix (m:=ZMod p) (reduce h 7)
  have eu := congrArg F e
  rw [map_mul,map_mul] at eu
  exact compose_similarity (((Matrix.isUnit_iff_isUnit_det _).mpr hU).map F) eu V 20160 hV

end Heisenberg.ScaledGrid
