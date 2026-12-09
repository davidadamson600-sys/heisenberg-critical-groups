import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.Card
import Heisenberg.GridQuotients
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# A coefficient field in low precision

Frobenius kills the maximal ideal modulo h^n for n ≤ p. Consequently its
value on a lift of a residue class is independent of the lift. Precomposing
with inverse Frobenius on the finite residue field gives a ring section.
-/

namespace Heisenberg.ScaledGrid

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {p n : ℕ} [hp : Fact p.Prime]

def jetResidue (h : R) (hρ : residue R h=0) (hn : 0 < n) : Jet h n →+* ResidueField R :=
  Ideal.Quotient.lift _ (residue R) fun x hx => by
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,map_pow,hρ,zero_pow hn.ne',zero_mul]

theorem jetResidue_reduce (h : R) (hρ : residue R h=0) (hn : 0 < n) (x : R) :
    jetResidue h hρ hn (reduce h n x) = residue R x := rfl

theorem coefficient_field [Finite (ResidueField R)] (h : R) (hρ : residue R h=0)
    (hm : maximalIdeal R = Ideal.span {h}) (hn : 0<n) (hnp : n≤p)
    (hc : (p:Jet h n) = 0) :
    ∃ φ : ResidueField R →+* Jet h n, ∀ x, jetResidue h hρ hn (φ x) = x := by
  let ρ := jetResidue h hρ hn
  haveI : Nontrivial (Jet h n) := ⟨⟨0,1,fun eq => zero_ne_one
    (by simpa only [map_zero,map_one] using congrArg ρ eq : (0:ResidueField R)=1)⟩⟩
  haveI : CharP (Jet h n) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hc
  haveI : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by rw [←map_natCast ρ,hc,map_zero])
  let F := (frobenius (Jet h n) p).comp (reduce h n)
  have hF (x : R) (hx : x ∈ maximalIdeal R) : F x = 0 := by
    rw [hm] at hx
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hx
    change (reduce h n (h*a))^p=0
    rw [map_mul,mul_pow,pow_eq_zero_of_le hnp (reduce_pow h n),zero_mul]
  let f : ResidueField R →+* Jet h n := Ideal.Quotient.lift _ F hF
  have hf (x : ResidueField R) : ρ (f x) = frobenius (ResidueField R) p x := by
    obtain ⟨a,rfl⟩ := residue_surjective x
    change ρ ((reduce h n a)^p) = (residue R a)^p
    rw [map_pow]
    rfl
  let e := RingEquiv.ofBijective (frobenius (ResidueField R) p)
    ⟨(frobenius (ResidueField R) p).injective,
      Finite.injective_iff_surjective.mp (frobenius (ResidueField R) p).injective⟩
  refine ⟨f.comp e.symm.toRingHom,fun x => ?_⟩
  change ρ (f (e.symm x)) = x
  rw [hf]
  exact e.apply_symm_apply x

end Heisenberg.ScaledGrid
