import Heisenberg.TreeProduct
import Heisenberg.AbelianPairing
import Mathlib.Data.Nat.Factorization.Basic

namespace Heisenberg.TreeProduct

open AbelianValuation Polynomial

variable {p : ℕ} [hp' : Fact p.Prime]

/-- The residue of the quotient by the displayed power suffices to certify
its exact order. No field extension or choice of uniformizer valuation is used. -/
theorem order_iff_unit_residue (x : Order p) (d : ℕ) :
    ExactPower (root p-1) x d ↔
    ∃ u : Order p, x = (root p-1)^d*u ∧ residue p u ≠ 0 := by
  constructor
  · rintro ⟨⟨u,hu⟩,hn⟩
    refine ⟨u,hu,?_⟩
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective u
    intro hz
    have he : ((f.eval 1 : ℤ) : ZMod p) = 0 := by simpa [residue,eval₂_at_one] using hz
    obtain ⟨a,ha⟩ := AbelianPairing.uniformizer_dvd_of_residue f
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
    exact hn ⟨a, by rw [hu,ha,pow_succ,mul_assoc]⟩
  · rintro ⟨u,hu,hρ⟩
    refine ⟨⟨u,hu⟩,?_⟩
    rintro ⟨v,hv⟩
    rw [hu,pow_succ,mul_assoc] at hv
    have he := ((uniformizer_regular p).pow d) hv
    exact hρ (by rw [he,map_mul,map_sub,residue_root,map_one,sub_self,zero_mul])

theorem exact_order_mul {x y : Order p} {a b : ℕ}
    (hx : ExactPower (root p-1) x a) (hy : ExactPower (root p-1) y b) :
    ExactPower (root p-1) (x*y) (a+b) := by
  obtain ⟨u,hu,hρ⟩ := (order_iff_unit_residue _ _).mp hx
  obtain ⟨v,hv,hσ⟩ := (order_iff_unit_residue _ _).mp hy
  refine (order_iff_unit_residue _ _).mpr ⟨u*v,?_,?_⟩
  · rw [hu,hv,pow_add]; ring
  · rw [map_mul]; exact mul_ne_zero hρ hσ

theorem exact_order_pow {x : Order p} {a : ℕ}
    (hx : ExactPower (root p-1) x a) (n : ℕ) :
    ExactPower (root p-1) (x^n) (a*n) := by
  obtain ⟨u,hu,hρ⟩ := (order_iff_unit_residue _ _).mp hx
  exact (order_iff_unit_residue _ _).mpr
    ⟨u^n,by rw [hu,mul_pow,pow_mul],by rw [map_pow]; exact pow_ne_zero n hρ⟩

theorem exact_order_prod {ι : Type*} [Fintype ι] (x : ι → Order p) (a : ι → ℕ)
    (h : ∀ i, ExactPower (root p-1) (x i) (a i)) :
    ExactPower (root p-1) (∏ i, x i) (∑ i, a i) := by
  choose u hu hρ using fun i => (order_iff_unit_residue _ _).mp (h i)
  refine (order_iff_unit_residue _ _).mpr ⟨∏ i, u i,?_,?_⟩
  · simp_rw [hu]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hρ i

theorem exact_order_unique {D : Type*} [CommRing D] {π x : D} {a b : ℕ}
    (hx : ExactPower π x a) (hy : ExactPower π x b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (hx.2 ((pow_dvd_pow π h).trans hy.1)).elim
  · exact h
  · exact (hy.2 ((pow_dvd_pow π h).trans hx.1)).elim

/-- The linear characters' entire contribution before removing the factor p³. -/
theorem abelian_product_order (hp : 5 ≤ p) :
    ExactPower (root p-1)
      (∏ q : {q : ZMod p × ZMod p // q ≠ (0,0)},
        -eigenvalue (root p) q.val.1 q.val.2) ((p-1)*(2*p + topMultiplicity p)) := by
  rw [← abelian_total_order hp]
  apply exact_order_prod
  intro q
  have he := eigenvalue_order hp q.val.1 q.val.2 (fun h => q.property (Prod.ext h.1 h.2))
  exact ⟨dvd_neg.mpr he.1, fun h => he.2 (dvd_neg.mp h)⟩

/-- The prime p has exact order p−1, including a proof that its normalized
residue is nonzero. -/
theorem prime_order (p : ℕ) [Fact p.Prime] :
    ExactPower (root p-1) (p : Order p) (p-1) := by
  obtain ⟨U,hU⟩ := CyclotomicTrace.ramification_witness p (Int.castRingHom (Order p))
  let u := U.eval₂ (Int.castRingHom (Order p)) (root p)
  have hu : (p:Order p) = (root p-1)^(p-1)*u := by
    rw [hU (root p) (root_relation p),mul_comm]
  obtain ⟨B,hB⟩ := CyclotomicTrace.eisenstein_shape p
  let q := Ideal.Quotient.mk (geomIdeal p)
  have hg : q (geom p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton_self _)
  have he : (root p-1)^(p-1)+(p:Order p)*(1+(root p-1)*q B)=0 := by
    change q (∑ i ∈ Finset.range p, (X:ℤ[X])^i) = 0 at hg
    rw [hB] at hg
    simpa only [map_add,map_pow,map_sub,map_one,map_mul,show q X = root p from rfl,
      show q (C (p:ℤ)) = (p:Order p) by simp] using hg
  have hunit : 1+u*(1+(root p-1)*q B) = 0 := by
    apply (uniformizer_regular p).pow (p-1)
    dsimp only
    rw [mul_add,mul_one,mul_zero,←mul_assoc,←hu]
    exact he
  refine (order_iff_unit_residue _ _).mpr ⟨u,hu,?_⟩
  intro hz
  have hr := congrArg (residue p) hunit
  simp [hz] at hr

/-- Uniformizer order of any positive integer, expressed in terms of its
ordinary prime factorization. -/
theorem integer_order (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hn : n≠0) :
    ExactPower (root p-1) (n:Order p) ((p-1)*(n.factorization p)) := by
  let m := n / p^(n.factorization p)
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out hn
  have hprod : p^(n.factorization p)*m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hr : ExactPower (root p-1) (m:Order p) 0 := by
    refine (order_iff_unit_residue _ _).mpr ⟨m,by simp,?_⟩
    rw [map_natCast]
    exact fun h => hm ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have h := exact_order_mul (exact_order_pow (prime_order p) (n.factorization p)) hr
  rw [← Nat.cast_pow,← Nat.cast_mul,hprod,add_zero] at h
  exact h

theorem root_power (p : ℕ) : (root p)^p = 1 := by
  apply sub_eq_zero.mp
  rw [←geom_sum_mul,root_relation,zero_mul]

theorem root_ne_one (p : ℕ) [Fact p.Prime] : root p ≠ 1 := by
  intro h
  have he : (root p-1)*(1:Order p) = (root p-1)*0 := by simp [h]
  have hz := congrArg (residue p) (uniformizer_regular p he)
  simp at hz

omit hp' in
theorem root_power_mod (n : ℕ) : (root p)^(n%p) = (root p)^n := by
  calc
    (root p)^(n%p) = (root p)^(n%p+p*(n/p)) := by simp [pow_add,pow_mul,root_power]
    _ = (root p)^n := by rw [Nat.mod_add_div]

omit hp' in
private theorem power_val (s x : ZMod p) :
    ((root p)^s.val)^x.val = (root p)^(s*x).val := by
  rw [←pow_mul,ZMod.val_mul,root_power_mod]

private theorem conjugate_relation (s : ZMod p) (hs : s≠0) :
    (∑ i ∈ Finset.range p, ((root p)^s.val)^i) = 0 := by
  let z := (root p)^s.val
  have h : (z-1)*(∑ i ∈ Finset.range (s⁻¹).val, z^i) = root p-1 := by
    rw [mul_comm,geom_sum_mul]
    change ((root p)^s.val)^(s⁻¹).val - 1 = _
    rw [power_val,mul_inv_cancel₀ hs,ZMod.val_one'' hp'.out.ne_one,pow_one]
  have hsum : (∑ i ∈ Finset.range p, z^i)*(z-1) = 0 := by
    rw [geom_sum_mul,show z^p=1 by rw [show z=(root p)^s.val from rfl,pow_right_comm,root_power,one_pow],sub_self]
  apply uniformizer_regular p
  dsimp only
  rw [mul_zero,←h]
  change (z-1)*(∑ i ∈ Finset.range (s⁻¹).val, z^i)*(∑ i ∈ Finset.range p, z^i) = 0
  rw [mul_comm _ (∑ i ∈ Finset.range p, z^i),←mul_assoc,hsum,zero_mul]

/-- Substitution ζ ↦ ζˢ in the integral order. -/
noncomputable def conjugate (s : ZMod p) (hs : s≠0) : Order p →+* Order p :=
  Ideal.Quotient.lift _ (eval₂RingHom (Int.castRingHom (Order p)) ((root p)^s.val)) (by
    intro f hf
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul]
    have h : (eval₂RingHom (Int.castRingHom (Order p)) ((root p)^s.val)) (geom p) = 0 := by
      simp [geom,eval₂_finset_sum,conjugate_relation s hs]
    rw [h,zero_mul])

theorem conjugate_root (s : ZMod p) (hs : s≠0) :
    conjugate s hs (root p) = (root p)^s.val := by simp [conjugate,root]

theorem conjugate_residue (s : ZMod p) (hs : s≠0) (x : Order p) :
    residue p (conjugate s hs x) = residue p x := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  let q := Ideal.Quotient.mk (geomIdeal p)
  have hf : ((residue p).comp ((conjugate s hs).comp q)) = (residue p).comp q := by
    apply Polynomial.ringHom_ext
    · intro n
      simp [q,show C n = (n:ℤ[X]) by simp]
    · simp only [RingHom.comp_apply,show q X=root p from rfl,conjugate_root,map_pow,residue_root,one_pow]
  exact DFunLike.congr_fun hf f

theorem conjugate_order (s : ZMod p) (hs : s≠0) {x : Order p} {d : ℕ}
    (hx : ExactPower (root p-1) x d) :
    ExactPower (root p-1) (conjugate s hs x) d := by
  obtain ⟨u,hu,hρ⟩ := (order_iff_unit_residue _ _).mp hx
  let v := ∑ i ∈ Finset.range s.val, (root p)^i
  have hv : (root p)^s.val-1 = (root p-1)*v := by rw [mul_comm,geom_sum_mul]
  have hn : residue p v = s := by simp [v,residue_root]
  refine (order_iff_unit_residue _ _).mpr ⟨v^d * conjugate s hs u,?_,?_⟩
  · rw [hu,map_mul,map_pow,map_sub,map_one,conjugate_root,hv,mul_pow,mul_assoc]
  · rw [map_mul,map_pow,hn,conjugate_residue]
    exact mul_ne_zero (pow_ne_zero d hs) hρ

theorem conjugate_central_det (t s : ZMod p) (hs : s≠0) :
    conjugate s hs (centralMatrix (root p) t 1).det = (centralMatrix (root p) t s).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change conjugate s hs (centralMatrix (root p) t 1 i j) = _
  unfold centralMatrix
  split_ifs <;> simp [conjugate_root,power_val,map_ofNat]

/-- The central-block product has the same order contribution for every
nontrivial central character, and each block occurs with multiplicity p. -/
theorem central_product_order (t : ZMod p) {d : ℕ}
    (hd : ExactPower (root p-1) (centralMatrix (root p) t 1).det d) :
    ExactPower (root p-1)
      (∏ s : {s : ZMod p // s≠0}, (centralMatrix (root p) t s.val).det ^ p)
      ((p-1)*(d*p)) := by
  have nc : Fintype.card {s : ZMod p // s≠0} = p-1 := by simp [Fintype.card_subtype_compl]
  have he : (∑ _ : {s : ZMod p // s≠0}, d*p) = (p-1)*(d*p) := by simp [nc]
  rw [←he]
  apply exact_order_prod
  intro s
  have h := conjugate_order s.val s.property hd
  rw [conjugate_central_det] at h
  exact exact_order_pow h p

end Heisenberg.TreeProduct
