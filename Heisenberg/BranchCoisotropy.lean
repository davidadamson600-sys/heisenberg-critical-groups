import Heisenberg.GraphCoords
import Heisenberg.BranchBounds
import Heisenberg.Splitting

namespace Heisenberg.Branches

open AbelianLattice
noncomputable section

/-- Data for a split node with an explicitly specified horizontal difference.
The two branches agree only in degree zero, and u − v = 2x. -/
structure Axes (k R : Type*) [Field k] [CommRing R] [Algebra k R]
    (p : ℕ) (I : Ideal R) (x : R) where
  u : R
  v : R
  uv : u*v=0
  up : u^p=0
  vp : v^p=0
  horizontal : u-v=2*x
  two : IsUnit (2:R)
  generators : I = Ideal.span {u,v}
  scalar : ∀ a : R, ∃ c : k, a-algebraMap k R c ∈ I
  dimension : Module.finrank k R=2*p-1

section General

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
variable {p : ℕ} {I : Ideal R} {x : R}

abbrev part (k : Type*) [Field k] [Algebra k R] (I : Ideal R) (a : ℕ) :=
  (I^a).restrictScalars k

theorem Axes.power (D : Axes k R p I x) {a : ℕ} (ha : 0<a) :
    I^a = Ideal.span {D.u^a,D.v^a} := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  exact (congrArg (fun C : Ideal R => C^(n+1)) D.generators).trans (pair_augmentation_power D.uv n)

theorem Axes.nil (D : Axes k R p I x) (hp : 0<p) : I^p=⊥ := by
  rw [D.power hp,D.up,D.vp,Set.pair_eq_singleton]
  exact Ideal.span_singleton_eq_bot.mpr rfl

theorem Axes.x_mem (D : Axes k R p I x) : x ∈ I := by
  apply (I.unit_mul_mem_iff_mem D.two).mp
  rw [←D.horizontal]
  apply I.sub_mem <;> exact D.generators.ge (Ideal.subset_span (by simp))

/-- The *original* horizontal difference is a parameter on both branches. -/
theorem Axes.step (D : Axes k R p I x) : Ideal.span {x} * I = I^2 := by
  have hu : D.u ∈ I := D.generators.ge (Ideal.subset_span (by simp))
  have hv : D.v ∈ I := D.generators.ge (Ideal.subset_span (by simp))
  apply le_antisymm
  · rw [pow_two]
    exact Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr D.x_mem)
  · rw [D.power (by decide : 0 < 2)]
    apply Ideal.span_le.mpr
    intro b hb
    rcases hb with rfl|rfl
    · apply Ideal.mem_span_singleton_mul.mpr
      refine ⟨2*D.u,I.mul_mem_left _ hu,?_⟩
      rw [show x*(2*D.u)=D.u*(2*x) by ring,←D.horizontal,mul_sub,D.uv,sub_zero,pow_two]
    · apply Ideal.mem_span_singleton_mul.mpr
      refine ⟨-(2*D.v),I.neg_mem (I.mul_mem_left _ hv),?_⟩
      rw [show x* -(2*D.v) = -(D.v*(2*x)) by ring,←D.horizontal,mul_sub,
        mul_comm D.v D.u,D.uv,zero_sub,neg_neg,pow_two]

theorem Axes.iterate (D : Axes k R p I x) {a : ℕ} (ha : 0<a) (d : ℕ) :
    Ideal.span {x^d} * I^a = I^(a+d) := by
  rw [←Ideal.span_singleton_pow]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',mul_assoc,ih]
    have h : a+d=(a+d-1)+1 := by omega
    conv_lhs => rw [h,pow_succ',←mul_assoc,D.step,←pow_add]
    congr 1
    omega

private theorem dimension_step [FiniteDimensional k R] (D : Axes k R p I x)
    {a : ℕ} (ha : 0<a) :
    Module.finrank k (part k I a) ≤ 2 + Module.finrank k (part k I (a+1)) := by
  let b : Bool → R := fun i => if i then D.u^a else D.v^a
  let W := Submodule.span k (Set.range b)
  let H := part k I (a+1)
  have include_one (j : Bool) (r : R) : r * b j ∈ W ⊔ H := by
    obtain ⟨c,hc⟩ := D.scalar r
    have hh : b j ∈ I^a := by
      rw [D.power ha]
      apply Ideal.subset_span
      cases j <;> simp [b]
    have hw : c • b j ∈ W := W.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
    have hm : (r-algebraMap k R c)*(b j) ∈ H := by
      change _ ∈ I^(a+1)
      rw [pow_succ']
      exact Ideal.mul_mem_mul hc hh
    exact Submodule.mem_sup.mpr ⟨_,hw,_,hm,by rw [Algebra.smul_def,sub_mul]; abel⟩
  have hle : part k I a ≤ W ⊔ H := by
    intro z hz
    change z ∈ I^a at hz
    rw [D.power ha,Ideal.mem_span_pair] at hz
    obtain ⟨r,s,rfl⟩ := hz
    exact Submodule.add_mem _ (include_one true r) (include_one false s)
  have hw : Module.finrank k W ≤ 2 := by
    simpa only [Fintype.card_bool] using finrank_range_le_card (R:=k) b
  exact (Submodule.finrank_mono hle).trans
    ((Submodule.finrank_add_le_finrank_add_finrank W H).trans (Nat.add_le_add_right hw _))

private theorem dimension_first [FiniteDimensional k R] (D : Axes k R p I x) :
    Module.finrank k R ≤ 1 + Module.finrank k (part k I 1) := by
  let b : Unit → R := fun _ => 1
  let W := Submodule.span k (Set.range b)
  let H := part k I 1
  have cover : (⊤ : Submodule k R) ≤ W ⊔ H := by
    intro r _
    obtain ⟨c,hc⟩ := D.scalar r
    have hm : r-algebraMap k R c ∈ H := by change _ ∈ I^1; simpa using hc
    have hw : c • (1:R) ∈ W := W.smul_mem _ (Submodule.subset_span ⟨(),rfl⟩)
    exact Submodule.mem_sup.mpr ⟨_,hw,_,hm,by rw [Algebra.smul_def,mul_one]; abel⟩
  have hw : Module.finrank k W ≤ 1 := by
    simpa only [Fintype.card_unit] using finrank_range_le_card (R:=k) b
  rw [←finrank_top k R]
  exact (Submodule.finrank_mono cover).trans
    ((Submodule.finrank_add_le_finrank_add_finrank W H).trans (Nat.add_le_add_right hw _))

private theorem dimension_compare [FiniteDimensional k R] (D : Axes k R p I x)
    {a b : ℕ} (ha : 0<a) (hab : a≤b) :
    Module.finrank k (part k I a) ≤ 2*(b-a) + Module.finrank k (part k I b) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have hstep := dimension_step D (show 0<b by omega)
    omega

/-- Every positive homogeneous degree below p contributes exactly two
dimensions. No assumption on the dimensions of the individual layers is used. -/
theorem Axes.dimension_power (D : Axes k R p I x) {a : ℕ} (ha : 0<a) (hap : a≤p) :
    Module.finrank k (part k I a) = 2*(p-a) := by
  letI : FiniteDimensional k R := .of_finrank_pos (by rw [D.dimension]; omega)
  have top : part k I p = ⊥ := by
    unfold part
    rw [D.nil (by omega)]
    rfl
  have h₁ := dimension_first D
  rw [D.dimension] at h₁
  have h₂ := dimension_compare D (by decide : 0<1) ha
  have h₃ := dimension_compare D ha hap
  rw [top,finrank_bot] at h₃
  omega

def horizontalOp (k : Type*) [Field k] [Algebra k R] (I : Ideal R) (a : ℕ) (x : R) :
    Module.End k (part k I a) where
  toFun z := ⟨x*z.val,(I^a).mul_mem_left x z.property⟩
  map_add' z w := Subtype.ext (mul_add x z.val w.val)
  map_smul' c z := Subtype.ext (mul_smul_comm c x z.val)

theorem horizontal_power (d : ℕ) {a : ℕ} (v : part k I a) :
    ((horizontalOp k I a x ^ d) v).val = x^d*v.val := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc,←ih]
    rfl

theorem Axes.horizontal_range (D : Axes k R p I x) {a : ℕ} (ha : 0<a) (d : ℕ) :
    (LinearMap.range (horizontalOp k I a x ^ d)).map (part k I a).subtype =
      part k I (a+d) := by
  ext z
  change (∃ y ∈ LinearMap.range (horizontalOp k I a x ^ d), y.val=z) ↔ z ∈ I^(a+d)
  rw [←D.iterate ha d,Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨y,⟨w,rfl⟩,rfl⟩
    exact ⟨w.val,w.property,(horizontal_power d w).symm⟩
  · rintro ⟨w,hw,rfl⟩
    let t : part k I a := ⟨w,hw⟩
    exact ⟨_,⟨t,rfl⟩,horizontal_power d t⟩

theorem Axes.rank_shift (D : Axes k R p I x) {a : ℕ} (ha : 0<a)
    {d : ℕ} (hd : a+d≤p) :
    Module.finrank k (LinearMap.range (horizontalOp k I a x ^ d)) = 2*(p-(a+d)) := by
  rw [←Submodule.finrank_map_subtype_eq (part k I a),D.horizontal_range ha]
  exact D.dimension_power (by omega) hd

/-- On I^a multiplication by x has two nilpotent blocks of common length p−a.
In particular its d-th kernel is precisely the image of the complementary power. -/
theorem Axes.kernel_shift (D : Axes k R p I x) {a : ℕ} (ha : 0<a)
    {d : ℕ} (hd : a+d≤p) :
    LinearMap.ker (horizontalOp k I a x ^ d) =
      LinearMap.range (horizontalOp k I a x ^ (p-a-d)) := by
  letI : FiniteDimensional k R := .of_finrank_pos (by rw [D.dimension]; omega)
  let X := horizontalOp k I a x
  have hzero : X^(p-a)=0 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have hm : ((X^(p-a)) v).val ∈ part k I (a+(p-a)) := by
      rw [← D.horizontal_range ha]
      exact ⟨_,⟨v,rfl⟩,rfl⟩
    unfold part at hm
    rw [show a+(p-a)=p by omega,D.nil (by omega)] at hm
    exact hm
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v,rfl⟩
    change (X^d) ((X^(p-a-d)) v) = 0
    rw [←Module.End.mul_apply,←pow_add,show d+(p-a-d)=p-a by omega,hzero]
    rfl
  · have hsum := (horizontalOp k I a x ^ d).finrank_range_add_finrank_ker
    rw [D.rank_shift ha hd,D.dimension_power ha (by omega)] at hsum
    rw [D.rank_shift ha (by omega : a+(p-a-d)≤p)]
    omega

end General

section Orthogonal
variable {k U : Type*} [Field k] [AddCommGroup U] [Module k U] [FiniteDimensional k U]

/-- Orthogonality to the d-th difference is equivalent to being killed by
that difference. Translation invariance supplies the adjoint identity. -/
theorem orthogonal_shift (P : U ≃ₗ[k] (U →ₗ[k] k)) (X : Module.End k U)
    (hinv : ∀ u v, P (u+X u) (v+X v) = P u v) (d : ℕ) (u : U) :
    (∀ v, P u ((X^d) v)=0) ↔ (X^d) u=0 := by
  let T : Module.End k U := 1+X
  have inj : Function.Injective T := by
    intro a b hab
    apply P.injective
    apply LinearMap.ext
    intro c
    rw [←hinv a c,←hinv b c]
    exact congrArg (fun y => P y (c+X c)) hab
  have sur : Function.Surjective T := LinearMap.surjective_of_injective inj
  have move (a b : U) : P (X a) (b+X b) = - P a (X b) := by
    have h := hinv a b
    rw [map_add P,LinearMap.add_apply,map_add] at h
    exact eq_neg_of_add_eq_zero_right (add_left_cancel (a:=P a b) (by
      rw [←add_assoc, h, add_zero]))
  induction d generalizing u with
  | zero =>
    rw [pow_zero]
    change (∀ v, P u v=0) ↔ u=0
    constructor
    · intro hz
      apply P.injective
      rw [map_zero]
      exact LinearMap.ext hz
    · rintro rfl v
      rw [map_zero]
      rfl
  | succ d ih =>
    have commute (v : U) : (X^d) (T v) = (X^d) v + X ((X^d) v) := by
      change (X^d) (v+X v) = _
      rw [map_add,←Module.End.mul_apply,←Module.End.mul_apply,←pow_succ,←pow_succ']
    rw [pow_succ,Module.End.mul_apply]
    refine Iff.trans ?_ (ih (X u))
    constructor
    · intro h v
      obtain ⟨w,rfl⟩ := sur v
      rw [commute,move,←Module.End.mul_apply,←pow_succ',pow_succ,h,neg_zero]
    · intro h v
      have hz := h (T v)
      rw [commute,move,←Module.End.mul_apply,←pow_succ',pow_succ,neg_eq_zero] at hz
      exact hz

end Orthogonal

section Form
variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
variable {p a r : ℕ} {I : Ideal R} {x : R}

/-- Perfect translation-invariant forms on the positive part of the node
make its high-degree subspace coisotropic in exactly the required range. -/
theorem Axes.coisotropic (D : Axes k R p I x) (ha : 0<a) (har : a≤r) (hr : 2*r ≤ p+a)
    (P : part k I a ≃ₗ[k] (part k I a →ₗ[k] k))
    (hinv : ∀ u v, P (u+horizontalOp k I a x u) (v+horizontalOp k I a x v) = P u v) :
    ∀ u : part k I a, (∀ v ∈ LinearMap.range (horizontalOp k I a x ^ (r-a)),
      P u v = 0) → u ∈ LinearMap.range (horizontalOp k I a x ^ (r-a)) := by
  letI : FiniteDimensional k R := .of_finrank_pos (by rw [D.dimension]; omega)
  let X := horizontalOp k I a x
  intro u hu
  have hk : u ∈ LinearMap.ker (horizontalOp k I a x ^ (r-a)) :=
    (orthogonal_shift P X hinv (r-a) u).mp (fun v => hu _ ⟨v,rfl⟩)
  rw [D.kernel_shift ha (by omega : a+(r-a)≤p)] at hk
  obtain ⟨v,hv⟩ := hk
  refine ⟨(X^(p-a-(r-a)-(r-a))) v,?_⟩
  change (X^(r-a)) ((X^(p-a-(r-a)-(r-a))) v) = u
  rw [←Module.End.mul_apply,←pow_add,show r-a+(p-a-(r-a)-(r-a))=p-a-(r-a) by omega]
  exact hv

end Form

section Graph
variable {k : Type*} [Field k] {p : ℕ}

theorem scalar_mod (v : A k p) :
    ∃ c : k, v-algebraMap k (A k p) c ∈ augmentation k p := by
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective v
  induction g using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c,?_⟩
    change algebraMap k (A k p) c - algebraMap k (A k p) c ∈ augmentation k p
    rw [sub_self]
    exact Ideal.zero_mem _
  | add a b ha hb =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    refine ⟨c+d,?_⟩
    rw [map_add,map_add,add_sub_add_comm]
    exact Ideal.add_mem _ hc hd
  | mul_X g i _ =>
    refine ⟨0,?_⟩
    rw [map_zero,sub_zero,map_mul]
    apply Ideal.mul_mem_left
    apply Ideal.subset_span
    cases i
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

private theorem nil_gen (i : Bool) : (gen p false i : A k p)^p=0 := by
  rw [gen,←map_pow,Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.subset_span
  cases i <;> simp

private theorem augmentation_relation : equation (xGen k p) (yGen k p)=0 := by
  have h : Ideal.Quotient.mk (ideal k p false)
      (relation false (MvPolynomial.X false) (MvPolynomial.X true)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simpa only [xGen,yGen,gen,relation,Bool.false_eq_true,if_false,equation,
    map_add,map_mul,map_pow,map_one,map_ofNat] using h

private theorem span_forward {R : Type*} [CommRing R] {x y w s : R}
    (hs : IsUnit s) (hl : IsUnit (leading x)) (h₂ : IsUnit (2:R))
    (hw : w = s * (2*leading x*y + linearTerm x)) :
    Ideal.span {x,y} = Ideal.span {w+x,w-x} := by
  let I : Ideal R := Ideal.span {x,y}
  let J : Ideal R := Ideal.span {w+x,w-x}
  have hx : x ∈ I := Ideal.subset_span (by simp)
  have hy : y ∈ I := Ideal.subset_span (by simp)
  have hwI : w ∈ I := by
    rw [hw]
    exact I.mul_mem_left _ (I.add_mem (I.mul_mem_left _ hy) (I.mul_mem_right _ hx))
  have hp : w+x ∈ J := Ideal.subset_span (by simp)
  have hm : w-x ∈ J := Ideal.subset_span (by simp)
  have hxJ : x ∈ J := by
    apply (J.unit_mul_mem_iff_mem h₂).mp
    rw [show 2*x=(w+x)-(w-x) by ring]
    exact J.sub_mem hp hm
  have hyJ : y ∈ J := by
    have h : w ∈ J := by simpa using J.sub_mem hp hxJ
    rw [hw,J.unit_mul_mem_iff_mem hs] at h
    apply (J.unit_mul_mem_iff_mem (h₂.mul hl)).mp
    simpa only [add_sub_cancel_right] using J.sub_mem h
      (show linearTerm x ∈ J from J.mul_mem_right _ hxJ)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro b hb
    rcases hb with rfl|rfl
    · exact hxJ
    · exact hyJ
  · apply Ideal.span_le.mpr
    intro b hb
    rcases hb with rfl|rfl
    · exact I.add_mem hwI hx
    · exact I.sub_mem hwI hx

variable [Fact p.Prime] [CharP k p]

/-- Construction on the original graph relation. The split coordinates are
chosen to have difference exactly twice the original horizontal variable. -/
theorem graph_axes (hp : 5≤p) (ω : k) (hω : ω^2+ω+1=0) :
    Nonempty (Axes k (A k p) p (augmentation k p) (xGen k p)) := by
  have hdim : Module.finrank k (A k p)=2*p-1 := by
    obtain ⟨e⟩ := quotient_equiv_of_cubic p hp ω hω
    exact e.toLinearEquiv.finrank_eq.trans (node_dimension p (by omega))
  letI : Nontrivial (A k p) := Module.nontrivial_of_finrank_pos (R:=k) (by rw [hdim]; omega)
  letI : CharP (A k p) p := charP_of_injective_algebraMap' k (A k p) p
  let x := xGen k p
  let y := yGen k p
  let ω' := algebraMap k (A k p) ω
  have hω' : ω'^2+ω'+1=0 := by simpa [ω'] using congrArg (algebraMap k (A k p)) hω
  have hn (a : ℕ) (ha : 0<a) (hb : a<p) : (a:k) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt ha hb ((CharP.cast_eq_zero_iff k p a).mp h)
  have h₂ : (2:k) ≠ 0 := hn 2 (by decide) (by omega)
  have h₃ : (3:k) ≠ 0 := hn 3 (by decide) (by omega)
  have hunit : IsUnit (2:A k p) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h₂).map (algebraMap k (A k p))
  have hu : (2*(2*ω'+1))^2 = -12 := by linear_combination 16*hω'
  have hz : IsUnit (2*(2*ω'+1)) := by
    have hz₀ : 2*(2*ω+1)≠0 := by
      have he : (2*(2*ω+1))^2 = -12 := by linear_combination 16*hω
      intro h
      rw [h,zero_pow (by decide : 2 ≠ 0)] at he
      have hh : (2:k)^2*3=0 := by linear_combination he
      exact (mul_ne_zero (pow_ne_zero _ h₂) h₃) hh
    simpa only [map_ofNat,map_add,map_mul,map_one,ω'] using (isUnit_iff_ne_zero.mpr hz₀).map (algebraMap k (A k p))
  let q := hunit.unit
  let z := hz.unit
  have hq : (q : A k p)=2 := hunit.unit_spec
  have hz' : (z : A k p)^2= -12 := by rw [show (z:A k p)=_ from hz.unit_spec,hu]
  obtain ⟨e,he⟩ := straighten_spec hp q z hq hz'
  let xn : N p (A k p) := ⟨x,nil_gen false⟩
  let yn : N p (A k p) := ⟨y,nil_gen true⟩
  let s := invRoot p z x
  let w := s*(2*leading x*y+linearTerm x)
  have hpair : ((e (xn,yn)).1.val,(e (xn,yn)).2.val) = (w+x,w-x) := (he (xn,yn)).2
  have h₁ : (e (xn,yn)).1.val=w+x := congrArg Prod.fst hpair
  have h₂' : (e (xn,yn)).2.val=w-x := congrArg Prod.snd hpair
  have hcross := (he (xn,yn)).1.mp (augmentation_relation (k:=k) (p:=p))
  rw [h₁,h₂'] at hcross
  have hs : IsUnit s := by
    obtain ⟨t,_,heq⟩ := lift_discriminant_spec hp z hz' xn
    rw [show s=(↑t⁻¹ : A k p) from heq.symm]
    exact (t⁻¹).isUnit
  refine ⟨⟨w+x,w-x,hcross,?_,?_,by ring,hunit,
    span_forward hs (leading_unit hunit xn) hunit rfl,scalar_mod,hdim⟩⟩
  · rw [←h₁]; exact (e (xn,yn)).1.property
  · rw [←h₂']; exact (e (xn,yn)).2.property

abbrev QuotientPart (k : Type*) [Field k] (p : ℕ) :=
  ↥(part k (augmentation k p) (firstDegree p))

def delta (k : Type*) [Field k] (p : ℕ) : Module.End k (QuotientPart k p) :=
  horizontalOp k (augmentation k p) (firstDegree p) (xGen k p)

def high (k : Type*) [Field k] (t : ZMod p) : Submodule k (QuotientPart k p) :=
  LinearMap.range (delta k p ^ (liftDegree t-firstDegree p))

theorem first_bounds (hp : 5≤p) : 0 < firstDegree p ∧ firstDegree p ≤ p := by
  by_cases he : p=5
  · subst p; decide
  · unfold firstDegree topMultiplicity
    split <;> omega

/-- The source of the abelian part of the second layer has the asserted dimension. -/
theorem quotient_part_dimension (hp : 5≤p) (ω : k) (hω : ω^2+ω+1=0) :
    Module.finrank k (QuotientPart k p) = 2*p-2-m₃ p := by
  obtain ⟨D⟩ := graph_axes hp ω hω
  obtain ⟨hl,hr⟩ := first_bounds hp
  change Module.finrank k (part k (augmentation k p) (firstDegree p)) = _
  rw [D.dimension_power hl hr]
  unfold firstDegree m₃ topMultiplicity
  split <;> omega

/-- The image of the prescribed horizontal differences is literally the
higher augmentation power in the original graph quotient. -/
theorem graph_high_power (hp : 5≤p) (ω : k) (hω : ω^2+ω+1=0) (t : ZMod p) :
    (high k t).map (part k (augmentation k p) (firstDegree p)).subtype =
      part k (augmentation k p) (liftDegree t) := by
  obtain ⟨D⟩ := graph_axes hp ω hω
  have le : firstDegree p ≤ liftDegree t := le_max_left _ _
  unfold high delta
  rw [D.horizontal_range (first_bounds hp).1, Nat.add_sub_of_le le]

/-- Section 7's coisotropic inclusion follows from invariance under the single
horizontal translation of the original graph. -/
theorem graph_coisotropic (hp : 5≤p) (ω : k) (hω : ω^2+ω+1=0) (t : ZMod p)
    (hcase : ¬ (p=5 ∧ Exceptional t))
    (P : QuotientPart k p ≃ₗ[k] (QuotientPart k p →ₗ[k] k))
    (hinv : ∀ u v, P (u+delta k p u) (v+delta k p v) = P u v) :
    ∀ u : QuotientPart k p, (∀ v ∈ high k t, P u v=0) → u ∈ high k t := by
  obtain ⟨D⟩ := graph_axes hp ω hω
  have hineq : 2*liftDegree t ≤ p+firstDegree p :=
    le_of_not_gt (mt (coisotropic_range hp t).mp hcase)
  exact D.coisotropic (first_bounds hp).1 (le_max_left _ _) hineq P hinv

theorem second_formula (hp : 5 ≤ p) (t : ZMod p) :
    2*p-2-m₃ p + (depth t-1)^2 = m₂ t := by
  by_cases he : p=5
  · subst p; revert t; decide
  by_cases hx : Exceptional t
  · by_cases h19 : p=19
    · subst p; simp [depth,m₂,m₃,topMultiplicity,hx]
    · simp only [depth,m₂,m₃,if_pos hx,if_neg h19]
      unfold topMultiplicity
      split <;> omega
  · simp only [depth,m₂,m₃,if_neg hx]
    unfold topMultiplicity
    split <;> omega

/-- After identifying the integral second pairing, its rank is forced by the
central contribution and agreement on the stated high-degree lifts. -/
theorem graph_rank_split {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (hp : 5≤p) (ω : k) (hω : ω^2+ω+1=0) (t : ZMod p) (hcase : ¬ (p=5 ∧ Exceptional t))
    (F : Form k (QuotientPart k p × W)) (hF : ∀ u v, F u v=F v u)
    (P : QuotientPart k p ≃ₗ[k] (QuotientPart k p →ₗ[k] k)) (hP : ∀ u v, P u v=P v u)
    (hinv : ∀ u v, P (u+delta k p u) (v+delta k p v) = P u v)
    (hagree : ∀ u ∈ high k t, ∀ v : QuotientPart k p × W, F (u,0) v=P u v.1)
    (hcentral : Module.finrank k (LinearMap.range (vertical F))=(depth t-1)^2) :
    Module.finrank k (LinearMap.range F)=m₂ t := by
  obtain ⟨D⟩ := graph_axes hp ω hω
  letI : FiniteDimensional k (A k p) := .of_finrank_pos (by rw [D.dimension]; omega)
  rw [coisotropic_rank_split F hF P hP (high k t) (graph_coisotropic hp ω hω t hcase P hinv) hagree,
    hcentral,quotient_part_dimension hp ω hω,second_formula hp]

end Graph
end
end Heisenberg.Branches
