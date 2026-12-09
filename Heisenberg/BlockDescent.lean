import Heisenberg.RamifiedOrder
import Heisenberg.TreeValuation

namespace Heisenberg.RamifiedOrder

open AbelianValuation TreeProduct

variable {p : ℕ} [hp' : Fact p.Prime]

/-- Compare the order computed in a ramified local extension with the exact
power in the original integral cyclotomic order. We only need the forward
unit implication for coefficients with nonzero residue. -/
theorem order_of_local_computation (hp : 5 ≤ p) (t : ZMod p) (d : ℕ)
    (compute : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
      [Algebra (ZMod p) (IsLocalRing.ResidueField R)] (h : R),
      IsLocalRing.residue R h = 0 → (1+h^2)^p=1 → 1+h^2≠1 →
      ∃ u : R, IsUnit u ∧ (centralMatrix (1+h^2) t 1).det = h^(2*d)*u) :
    ExactPower (root p-1) (centralMatrix (root p) t 1).det d := by
  obtain ⟨R,cr,dom,loc,h,ι,hn,hρ,hr,hu,hchar⟩ := exists_domain p
  letI : CharP (IsLocalRing.ResidueField R) p :=
    (CharP.charP_iff_prime_eq_zero hp'.out).mpr hchar
  letI : Algebra (ZMod p) (IsLocalRing.ResidueField R) :=
    (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField R)).toAlgebra
  have hz : (1+h^2)^p=1 := by rw [←hr,←map_pow,root_power,map_one]
  have hne : 1+h^2≠1 := fun e => pow_ne_zero 2 hn (add_left_cancel (e.trans (add_zero _).symm))
  obtain ⟨u,hunit,he⟩ := compute R h hρ hz hne
  obtain ⟨n,hord⟩ := central_order_exists hp t
  obtain ⟨v,hv,hv'⟩ := (order_iff_unit_residue _ _).mp hord
  have hm : ι.mapMatrix (centralMatrix (root p) t 1) = centralMatrix (1+h^2) t 1 := by
    ext i j
    change ι (centralMatrix (root p) t 1 i j) = _
    unfold centralMatrix
    split_ifs <;> simp [hr,map_ofNat]
  have eq := congrArg ι hv
  rw [RingHom.map_det,hm,he,map_mul,map_pow,map_sub,hr,map_one,add_sub_cancel_left,←pow_mul] at eq
  have exact_h (b : R) (hb : IsUnit b) (m : ℕ) : ExactPower h (h^m*b) m := by
    refine ⟨dvd_mul_right _ _,?_⟩
    rintro ⟨c,hc⟩
    rw [pow_succ,mul_assoc] at hc
    have hvb := mul_left_cancel₀ (pow_ne_zero m hn) hc
    have hb' := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hb
    exact hb' (by rw [hvb,map_mul,hρ,zero_mul])
  have hc := exact_h u hunit (2*d)
  rw [eq] at hc
  have hd := exact_order_unique hc (exact_h (ι v) ((hu v).mpr hv') (2*n))
  rwa [show d=n by omega]

end Heisenberg.RamifiedOrder
