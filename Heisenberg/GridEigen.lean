import Heisenberg.SpectralLattice
import Heisenberg.GridSeven
import Heisenberg.GridResidue

/-!
# Identifying the small Hensel root by a finite-order eigenpair

The comparison uses only the split projector and the inverse on the
complement. No eigenbasis over the truncated ring is required.
-/

namespace Heisenberg.ScaledGrid

open SpectralLattice IsLocalRing Matrix

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {R S k : Type*} [CommRing R] [CommRing S] [Field k]

theorem unit20160 (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R)) : IsUnit (20160:R) := by
  apply isUnit_of_dvd_unit _ (hu 8 (by decide))
  exact ⟨2,by norm_num [Nat.factorial]⟩

theorem jet_unit [IsLocalRing R] {h : R} (hρ : residue R h=0) {n : ℕ} (hn : 0<n)
    (x : Jet h n) (hx : jetResidue h hρ hn x ≠ 0) : IsUnit x := by
  obtain ⟨a,rfl⟩ := (Ideal.Quotient.mk_surjective (I:=cut h n)) x
  exact ((residue_ne_zero_iff_isUnit a).mp hx).map (reduce h n)

theorem primitive_mulVec (ρ : S →+* k) (V : Mat p S) (hV : IsUnit V)
    (w : ZMod p → S) (hw : ρ ∘ w ≠ 0) : ρ ∘ (V *ᵥ w) ≠ 0 := by
  have h : ρ ∘ (V *ᵥ w) = V.map ρ *ᵥ (ρ ∘ w) := funext (ρ.map_mulVec _ _)
  rw [h]
  intro hz
  apply hw
  apply Matrix.mulVec_injective_of_isUnit (hV.map (RingHom.mapMatrix (m:=ZMod p) ρ))
  rw [Matrix.mulVec_zero]
  exact hz

theorem split_eigenvalue (ρ : S →+* k) (hunit : ∀ x, ρ x ≠ 0 → IsUnit x)
    {A P T : Mat p S} {r : S} (hs : Split A (algebraMap S _ r) P T)
    (b : S) (hb : ρ b=0) (w : ZMod p → S) (hw : ρ ∘ w ≠ 0) (he : A *ᵥ w = b • w) :
    r = b := by
  have hz : b • (T *ᵥ w) = w - P *ᵥ w := by
    rw [←Matrix.mulVec_smul,←he,Matrix.mulVec_mulVec,hs.complement_right,Matrix.sub_mulVec,
      Matrix.one_mulVec]
  have hr : P * A = r • P := by simpa only [Algebra.smul_def] using hs.eigen_right
  have hpw : b • (P *ᵥ w) = r • (P *ᵥ w) := by
    rw [←Matrix.mulVec_smul,←he,Matrix.mulVec_mulVec,hr,Matrix.smul_mulVec_assoc]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have hpi : ρ ((P *ᵥ w) i) = ρ (w i) := by
    have hh := congrArg ρ (congrFun hz i)
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,hb,zero_mul,Pi.sub_apply,map_sub] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  have hv : IsUnit ((P *ᵥ w) i) := hunit _ (by rw [hpi]; exact hi)
  exact hv.mul_right_cancel (congrFun hpw i).symm

theorem compare_conjugate (ρ : S →+* k) (hunit : ∀ x, ρ x ≠ 0 → IsUnit x)
    {A P T : Mat p S} {r : S} (hs : Split A (algebraMap S _ r) P T)
    {B V : Mat p S} (hV : IsUnit V) (c : S) (hc : IsUnit c) (hB : (c • A) * V = V * B)
    (b : S) (hb : ρ b=0) (w : ZMod p → S) (hw : ρ ∘ w ≠ 0)
    (he : B *ᵥ w = (c*b) • w) : r = b := by
  apply split_eigenvalue ρ hunit hs b hb _ (primitive_mulVec ρ V hV w hw)
  have e : c • (A *ᵥ (V *ᵥ w)) = c • (b • (V *ᵥ w)) := by
    rw [Matrix.mulVec_mulVec,←Matrix.smul_mulVec_assoc,←Matrix.smul_mul,hB,←Matrix.mulVec_mulVec,
      he,Matrix.mulVec_smul,smul_smul]
  funext i
  exact hc.mul_left_cancel (congrFun e i)

theorem split_specialization {A P T : Mat p R} {r : R} (hs : Split A (algebraMap R _ r) P T)
    (ρ : R →+* S) :
    Split (A.map ρ) (algebraMap S _ (ρ r)) (P.map ρ) (T.map ρ) := by
  have e := hs.map (RingHom.mapMatrix (m:=ZMod p) ρ)
  rw [Algebra.algebraMap_eq_smul_one,matrix_smul_map,map_one,←Algebra.algebraMap_eq_smul_one] at e
  exact e

end Heisenberg.ScaledGrid
