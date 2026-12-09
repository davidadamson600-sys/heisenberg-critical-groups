import Heisenberg.GridCenter

namespace Heisenberg.ScaledGrid

open TruncatedCosh

noncomputable section

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

theorem scaledJet_map (ρ : R →+* S) (A B C : Mat p R) (v : R) (j : ℕ) :
    ρ.mapMatrix (scaledJet A B C v j) =
      scaledJet (ρ.mapMatrix A) (ρ.mapMatrix B) (ρ.mapMatrix C) (ρ v) j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 =>
    simp only [scaledJet,triple,matrix_smul_map,map_add,map_mul,map_one,map_pow,map_ofNat,map_zero]

theorem centeredSeries_map (p : ℕ) [Fact p.Prime] (ρ : R →+* S)
    (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R)) (h v : R) :
    ρ.mapMatrix (centeredSeries p h v) = centeredSeries p (ρ h) (ρ v) := by
  have hs : ρ (speed h) = speed (ρ h) := by
    rw [speed,map_mul,inv_map ρ _ (unit384 hu)]
    simp [speed,map_ofNat]
  simp only [centeredSeries,matrix_smul_map,map_pow,hs,map_sum,eta_map hu,
    scaledJet_map,map_neg,map_add,truncW_map,truncD_map]

theorem cancel_matrix [IsDomain R] {h : R} (hh : h ≠ 0) (n d : ℕ)
    (A B : Mat p (Jet h (n+d)))
    (e : (reduce h (n+d) h)^d • A = (reduce h (n+d) h)^d • B) :
    (lowerPrecision h (Nat.le_add_right n d)).mapMatrix A =
      (lowerPrecision h (Nat.le_add_right n d)).mapMatrix B := by
  ext i j
  exact cancel_jet hh n d _ _ (congrArg (fun M : Mat p (Jet h (n+d)) => M i j) e)

theorem order_seven_similarity [IsLocalRing R] [IsDomain R]
    (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R)) (t : ZMod p)
    {h : R} (hh : h ≠ 0) (hρ : IsLocalRing.residue R h = 0)
    (hc : (p:Jet h 10)=0) (v : R) (hv : 6*v = 1-2*(t.val:R))
    (A : Mat p R) (hA : (reduce h 9 h)^2 • A.map (reduce h 9) =
      recipe p ((1+(reduce h 9 h)^2)^t.val) ((1+(reduce h 9 h)^2)^(-t).val)
        (1+reduce h 9 h • truncW p (Jet h 9)) (integralS p (reduce h 9 h))) :
    ∃ U : (Mat p (Jet h 7))ˣ,
      ((20160:Jet h 7) • A.map (reduce h 7)) * (U:Mat p (Jet h 7)) =
      (U:Mat p (Jet h 7)) * centeredSeries p (reduce h 7 h) (reduce h 7 v) := by
  have hv9 : 6*(reduce h 9 v) = 1-2*(t.val:Jet h 9) := by
    simpa only [map_mul,map_sub,map_natCast,map_one,map_ofNat] using congrArg (reduce h 9) hv
  obtain ⟨P,hP⟩ := order_nine_similarity hu t hh hρ hc (reduce h 9 v) hv9 _ hA
  let ρ := lowerPrecision h (Nat.le_add_right 7 2)
  have e := cancel_matrix hh 7 2 _ _ hP
  have em : ρ.mapMatrix (A.map (reduce h 9)) = A.map (reduce h 7) := rfl
  refine ⟨Units.map (ρ.mapMatrix.toMonoidHom) P,?_⟩
  change ρ.mapMatrix _ = ρ.mapMatrix _ at e
  rw [map_mul,map_mul,matrix_smul_map,map_ofNat,em,
    centeredSeries_map _ _ (map_factorial_units (reduce h 9) hu)] at e
  exact e

end

end Heisenberg.ScaledGrid
