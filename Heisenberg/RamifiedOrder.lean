import Heisenberg.TreeFactors
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
An explicit integral domain containing a square root h of ζ−1. First impose
Φ_p(1+X²), which is Eisenstein, then localize at the kernel of evaluation
at X=0 modulo p. The map from the old cyclotomic order preserves precisely
the units of the localization at its distinguished residue prime.
-/

namespace Heisenberg.RamifiedOrder

open AbelianValuation Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def relation (p : ℕ) : ℤ[X] := (geom p).comp (1 + X^2)

private theorem monic_relation (p : ℕ) [hp : Fact p.Prime] : (relation p).Monic := by
  have hm : (geom p).Monic := monic_geom_sum_X hp.out.ne_zero
  have ha : (1 + X^2 : ℤ[X]).Monic := by
    simpa [add_comm] using monic_X_pow_add_C (1:ℤ) (by decide : 2 ≠ 0)
  apply hm.comp ha
  rw [add_comm,←C_1 (R:=ℤ),natDegree_X_pow_add_C]
  decide

theorem constant_relation (p : ℕ) : (relation p).coeff 0 = (p:ℤ) := by
  rw [coeff_zero_eq_eval_zero,relation,eval_comp]
  simp [geom,eval_finset_sum]

theorem reduction (p : ℕ) [Fact p.Prime] :
    (relation p).map (Int.castRingHom (ZMod p)) = X^(2*(p-1)) := by
  obtain ⟨B,hB⟩ := CyclotomicTrace.eisenstein_shape p
  rw [relation,geom,hB,add_comp,pow_comp,sub_comp,X_comp,one_comp,mul_comp,C_comp]
  simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,pow_mul]

theorem degree_relation (p : ℕ) [Fact p.Prime] : (relation p).natDegree = 2*(p-1) := by
  rw [←(monic_relation p).natDegree_map (Int.castRingHom (ZMod p)),reduction,natDegree_X_pow]

theorem irreducible_relation (p : ℕ) [hp : Fact p.Prime] : Irreducible (relation p) := by
  have hpr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  let P := Ideal.span ({(p:ℤ)} : Set ℤ)
  have hP : P.IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
  have he : (relation p).IsEisensteinAt P := by
    apply (monic_relation p).isEisensteinAt_of_mem_of_not_mem hP.ne_top
    · intro n hn
      rw [degree_relation] at hn
      rw [Ideal.mem_span_singleton,←ZMod.intCast_zmod_eq_zero_iff_dvd]
      change Int.castRingHom (ZMod p) ((relation p).coeff n) = 0
      rw [←coeff_map,reduction,coeff_X_pow]
      simp [hn.ne,hn.ne']
    · rw [constant_relation,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      intro h
      have hs : (p:ℤ)^2 ∣ (p:ℤ)^1 := by simpa using h
      exact (by decide : ¬ 2 ≤ 1) ((pow_dvd_pow_iff hpr.ne_zero hpr.not_unit).mp hs)
  exact he.irreducible hP (monic_relation p).isPrimitive
    (by rw [degree_relation]; have := hp.out.one_lt; omega)

noncomputable def J (p : ℕ) := Ideal.span ({relation p} : Set ℤ[X])
abbrev B (p : ℕ) := ℤ[X] ⧸ J p

noncomputable def specialization (p : ℕ) : B p →+* ZMod p :=
  Ideal.Quotient.lift _ (eval₂RingHom (Int.castRingHom (ZMod p)) 0) (by
    intro f hf
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul]
    have hz : eval₂RingHom (Int.castRingHom (ZMod p)) 0 (relation p) = 0 := by
      rw [coe_eval₂RingHom,eval₂_at_zero,constant_relation]
      simp
    rw [hz,zero_mul])

noncomputable def embed (p : ℕ) : Order p →+* B p :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (J p)).comp (compRingHom (1+X^2))) (by
    intro f hf
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul]
    have hz : ((Ideal.Quotient.mk (J p)).comp (compRingHom (1+X^2))) (geom p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (relation p))
    rw [hz,zero_mul])

theorem specialize_embed (x : Order p) : specialization p (embed p x) = residue p x := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  change eval₂ (Int.castRingHom (ZMod p)) 0 (f.comp (1+X^2)) = eval₂ (Int.castRingHom (ZMod p)) 1 f
  rw [eval₂_comp]
  simp

theorem exists_domain (p : ℕ) [hp : Fact p.Prime] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R)
      (h : R) (ι : Order p →+* R), h ≠ 0 ∧ IsLocalRing.residue R h = 0 ∧
        ι (root p) = 1+h^2 ∧ (∀ x, IsUnit (ι x) ↔ residue p x ≠ 0) ∧
        (p:IsLocalRing.ResidueField R) = 0 := by
  let q := Ideal.Quotient.mk (J p)
  haveI hJ : (J p).IsPrime :=
    (Ideal.span_singleton_prime (irreducible_relation p).ne_zero).mpr (irreducible_relation p).prime
  letI : IsDomain (B p) := Ideal.Quotient.isDomain (J p)
  let m := RingHom.ker (specialization p)
  haveI hm : m.IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime m
  let f := algebraMap (B p) R
  have hi : Function.Injective f := IsLocalization.injective R m.primeCompl_le_nonZeroDivisors
  have reduce (a : B p) : IsLocalRing.residue R (f a) = 0 ↔ specialization p a = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff,IsLocalization.AtPrime.to_map_mem_maximal_iff R m]
    rfl
  refine ⟨R,inferInstance,inferInstance,inferInstance,f (q X),f.comp (embed p),?_,?_,?_,?_,?_⟩
  · rw [Ne,map_eq_zero_iff f hi]
    intro hx
    have hd := natDegree_le_of_dvd (Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp hx)) X_ne_zero
    rw [degree_relation,natDegree_X] at hd
    have := hp.out.one_lt
    omega
  · rw [reduce]
    change eval₂ (Int.castRingHom (ZMod p)) 0 X = 0
    rw [eval₂_X]
  · have he : embed p (root p) = 1+(q X)^2 := by
      change q (X.comp (1+X^2)) = _
      rw [X_comp,map_add,map_one,map_pow]
    rw [RingHom.comp_apply,he,map_add,map_one,map_pow]
  · intro x
    rw [RingHom.comp_apply,←IsLocalRing.residue_ne_zero_iff_isUnit,Ne,reduce,specialize_embed]
  · have ht := (reduce (p:B p)).mpr (by simp)
    rw [map_natCast f,map_natCast] at ht
    exact ht

end Heisenberg.RamifiedOrder
