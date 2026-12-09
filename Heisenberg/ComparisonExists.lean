import Heisenberg.WeightedResidue
import Heisenberg.UniformTree
import Heisenberg.QuadraticField

/-!
# Simultaneous realization of the rational and integral comparison

The same coefficient in the original cyclotomic order supplies the
determinant and its leading residue. The scalar extension used to split
the oscillator is made only on the residue side.
-/

namespace Heisenberg.CentralCharacter

open AbelianValuation TreeProduct

variable {p : ℕ} [Fact p.Prime]

theorem exists_comparison (hp : 5≤p) (t : ZMod p) :
    ∃ (K R k : Type) (_ : Field K) (_ : CharZero K) (_ : CommRing R) (_ : IsDomain R)
      (_ : Field k) (_ : Algebra (ZMod p) k) (_ : Comparison t K R k) (ω κ : k),
      ω^2+ω+1=0 ∧ κ*(ω^2-ω)=1 := by
  obtain ⟨R,hR,hD,hL,h,ι,hn,hρ,hroot,hunit,hchar⟩ := RamifiedOrder.exists_domain p
  let F := IsLocalRing.ResidueField R
  letI : CharP F p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hchar
  obtain ⟨k,hk,hFk,ω,hω⟩ := splitting_field F
  let σ := algebraMap F k
  letI : Algebra (ZMod p) k := (σ.comp (ZMod.castHom (dvd_refl p) F)).toAlgebra
  let ρ := σ.comp (IsLocalRing.residue R)
  have h3 : (3:k)≠0 := by
    have he := (map_ne_zero_iff _ (algebraMap (ZMod p) k).injective).mpr (three_ne hp)
    rwa [map_ofNat] at he
  have hnorm : ω^2-ω ≠ 0 := by
    have hs : (ω^2-ω)^2 = -3 := by linear_combination (ω^2-3*ω+3)*hω
    intro he
    rw [he,zero_pow (by decide : (2:ℕ) ≠ 0)] at hs
    exact h3 (neg_eq_zero.mp hs.symm)
  have hd : ExactPower (root p-1) (δ t) (p-1+depth t) :=
    (tree_valuation_iff hp t).mp (spanning_tree_valuation hp t)
  obtain ⟨a,ha,ha'⟩ := (order_iff_unit_residue _ _).mp hd
  have hδ : ι (δ t) = h^(2*(p-1+depth t))*ι a := by
    rw [ha,map_mul,map_pow,map_sub,hroot,map_one,add_sub_cancel_left,←pow_mul]
  have hρ' : ρ h=0 := by rw [show ρ h=σ (IsLocalRing.residue R h) from rfl,hρ,map_zero]
  have hu : ρ (ι a) ≠ 0 := (((hunit a).mpr ha').map ρ).ne_zero
  letI := order_domain p
  letI := order_charZero p
  let K := FractionRing (Order p)
  let j := algebraMap (Order p) K
  have hj : Function.Injective j := IsFractionRing.injective _ _
  let ψ := j.toMonoidHom.compAddChar (χ p)
  have h₁ : ψ 1 = j (root p) := congrArg j (χ_one p)
  have hψ : ψ ≠ 0 := by
    intro he
    apply root_ne_one p
    apply hj
    rw [←h₁,he,map_one j]
    rfl
  let D : Comparison t K R k :=
    ⟨j,hj,ψ,hψ,h₁,ι,ρ,h,hn,hρ',hroot,hd,ι a,hδ,hu⟩
  exact ⟨K,R,k,inferInstance,inferInstance,hR,hD,hk,inferInstance,D,ω,
    (ω^2-ω)⁻¹,hω,inv_mul_cancel₀ hnorm⟩

end Heisenberg.CentralCharacter
