import Heisenberg.Arithmetic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.CharP.Algebra

namespace Heisenberg.AbelianLattice

variable {R : Type*} [CommRing R]

/-- The numerator of the signed abelian Laplacian after substituting the
augmentation coordinates x and y and clearing (1+x)(1+y). -/
def equation (x y : R) : R :=
  x^2*(1+y) + y^2*(1+x) + (x+y+x*y)^2

def leading (x : R) := (1+x)*(2+x)
def linearTerm (x : R) := x*(2+3*x)
def discUnit (x : R) := x^2-12*x-12

theorem cleared_laplacian (a b : Rˣ) :
    (a:R)*b*((a:R)+(↑a⁻¹:R)+(b:R)+(↑b⁻¹:R)+(a:R)*b+(↑a⁻¹:R)*(↑b⁻¹:R)-6)
      = equation ((a:R)-1) ((b:R)-1) := by
  unfold equation
  have ha : (a:R)*(↑a⁻¹:R)=1 := a.mul_inv
  have hb : (b:R)*(↑b⁻¹:R)=1 := b.mul_inv
  linear_combination (b + (↑b⁻¹:R)*(b:R))*ha + (a+1)*hb

theorem complete_square (x y : R) :
    (2*leading x*y+linearTerm x)^2 - discUnit x*x^2 = 4*leading x*equation x y := by
  unfold leading linearTerm discUnit equation
  ring

variable {p : ℕ} [Fact p.Prime] [CharP R p]

theorem add_pow_char (x y : R) : (x+y)^p=x^p+y^p := by
  have hp := (Fact.out : p.Prime)
  have binom (k : ℕ) (hk : 0<k) (hl : k<p) : p ∣ p.choose k := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hd : n.succ ∣ n.succ.choose m.succ * m.succ :=
      Nat.succ_mul_choose_eq n m ▸ dvd_mul_right n.succ (n.choose m)
    exact (hp.dvd_mul.mp hd).resolve_right (Nat.not_dvd_of_pos_of_lt hk hl)
  have hzero : (∑ k ∈ Finset.Ioo 0 p, x^k*y^(p-k)*(p.choose k:R))=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioo.mp hk
    rw [(CharP.cast_eq_zero_iff R p _).mpr (binom k h₁ h₂),mul_zero]
  calc
    _ = x^p+y^p+∑ k ∈ Finset.Ioo 0 p, x^k*y^(p-k)*(p.choose k:R) := by
      simp_rw [(Commute.all x y).add_pow, ←Nat.Ico_zero_eq_range, Nat.Ico_succ_right,
        Finset.Icc_eq_cons_Ico (Nat.zero_le _), Finset.sum_cons, Finset.Ico_eq_cons_Ioo hp.pos,
        Finset.sum_cons, tsub_self, tsub_zero, pow_zero, Nat.choose_zero_right, Nat.choose_self,
        Nat.cast_one, mul_one, one_mul, ←add_assoc]
    _ = _ := by rw [hzero,add_zero]

theorem sub_pow_char (x y : R) : (x-y)^p=x^p-y^p := by
  have h := add_pow_char (p:=p) (x-y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

abbrev N (p : ℕ) (R : Type*) [CommRing R] := {x : R // x ^ p = 0}

omit [Fact p.Prime] [CharP R p] in
theorem leading_unit (h2 : IsUnit (2:R)) (x : N p R) : IsUnit (leading x.val) :=
  (IsNilpotent.isUnit_one_add ⟨p,x.property⟩).mul
    ((show IsNilpotent x.val from ⟨p,x.property⟩).isUnit_add_left_of_commute h2 (.all ..))

def invRoot (p : ℕ) (z : Rˣ) (x : R) := (↑z⁻¹:R)*(1+(↑z⁻¹:R)^2*x*(x-12))^(p/2)

def forward (p : ℕ) (z : Rˣ) (x y : R) : R × R :=
  let w := invRoot p z x*(2*leading x*y + linearTerm x)
  (w+x,w-x)

/-- The unit discriminant admits an explicit square root in every truncated
characteristic-p algebra after adjoining a square root of −12 to the scalars. -/
theorem lift_discriminant_spec (hp : 5 ≤ p) (z : Rˣ) (hz : (z:R)^2 = -12) (x : N p R) :
    ∃ s : Rˣ, (s:R)^2 = discUnit x.val ∧ (↑s⁻¹:R) = invRoot p z x.val := by
  let v := (↑z⁻¹:R)^2 * x.val * (x.val-12)
  have hv : v^p=0 := by simp [v, mul_pow,x.property]
  let he : IsUnit (1+v) := (show IsNilpotent v from ⟨p,hv⟩).isUnit_one_add
  let e := he.unit
  have heq : (e:R)=1+v := he.unit_spec
  have hpow : (e:R)^p=1 := by rw [heq,add_pow_char,one_pow,hv,add_zero]
  have hodd := Nat.Prime.mod_two_eq_one_iff_ne_two.mpr (show p≠2 by omega)
  have hexp : (p/2+1)*2=p+1 := by omega
  refine ⟨z*e^(p/2+1),?_⟩
  constructor
  · change ((z:R)*(e:R)^(p/2+1))^2=_
    rw [mul_pow, ← pow_mul, hexp, pow_succ (e:R) p, hpow, one_mul, heq]
    have hzi : (z:R)^2*(↑z⁻¹:R)^2=1 := by rw [←mul_pow,Units.mul_inv,one_pow]
    unfold discUnit
    dsimp [v]
    linear_combination hz + x.val*(x.val-12)*hzi
  · have hsum : p/2+1+p/2=p := by omega
    apply (z*e^(p/2+1)).isUnit.mul_right_inj.mp
    rw [Units.mul_inv]
    change 1 = ((z:R)*(e:R)^(p/2+1))*((↑z⁻¹:R)*(1+v)^(p/2))
    rw [← heq, mul_mul_mul_comm, Units.mul_inv, one_mul, ← pow_add,hsum,hpow]

theorem lift_discriminant (hp : 5 ≤ p) (z : Rˣ) (hz : (z:R)^2 = -12) (x : N p R) :
    ∃ s : Rˣ, (s:R)^2 = discUnit x.val := by
  obtain ⟨s,hs,_⟩ := lift_discriminant_spec hp z hz x
  exact ⟨s,hs⟩

private def plus (a b : N p R) : N p R :=
  ⟨a.val+b.val, by rw [add_pow_char,a.property,b.property,add_zero]⟩

private def minus (a b : N p R) : N p R :=
  ⟨a.val-b.val, by rw [sub_pow_char,a.property,b.property,sub_zero]⟩

private def scale (u : R) (a : N p R) : N p R :=
  ⟨u*a.val, by rw [mul_pow,a.property,mul_zero]⟩

private def affine (a : Rˣ) (b : N p R) : N p R ≃ N p R where
  toFun y := plus (scale a y) b
  invFun y := scale (↑a⁻¹:R) (minus y b)
  left_inv y := by
    apply Subtype.ext
    change (↑a⁻¹:R)*((a:R)*y.val+b.val-b.val)=y.val
    rw [add_sub_cancel_right,←mul_assoc,Units.inv_mul,one_mul]
  right_inv y := by
    apply Subtype.ext
    change (a:R)*((↑a⁻¹:R)*(y.val-b.val))+b.val=y.val
    rw [←mul_assoc,Units.mul_inv,one_mul,sub_add_cancel]

private def splitLinear (q : Rˣ) (hq : (q:R)=2) : N p R × N p R ≃ N p R × N p R where
  toFun a := (plus a.2 a.1, minus a.2 a.1)
  invFun a := (scale (↑q⁻¹:R) (minus a.1 a.2),scale (↑q⁻¹:R) (plus a.1 a.2))
  left_inv := by
    rintro ⟨x,y⟩
    have hi : (↑q⁻¹:R)*2=1 := hq ▸ q.inv_mul
    apply Prod.ext <;> apply Subtype.ext
    · change (↑q⁻¹:R)*((y.val+x.val)-(y.val-x.val))=x.val
      linear_combination x.val*hi
    · change (↑q⁻¹:R)*((y.val+x.val)+(y.val-x.val))=y.val
      linear_combination y.val*hi
  right_inv := by
    rintro ⟨a,b⟩
    have hi : (↑q⁻¹:R)*2=1 := hq ▸ q.inv_mul
    apply Prod.ext <;> apply Subtype.ext
    · change (↑q⁻¹:R)*(a.val+b.val)+(↑q⁻¹:R)*(a.val-b.val)=a.val
      linear_combination a.val*hi
    · change (↑q⁻¹:R)*(a.val+b.val)-(↑q⁻¹:R)*(a.val-b.val)=b.val
      linear_combination b.val*hi

/-- A change of coordinates on pairs of p-nilpotent elements taking the abelian
Laplacian relation to the union of the two coordinate axes. This works in any
commutative characteristic-p algebra with the specified scalars. -/
theorem straighten_spec (hp : 5 ≤ p) (q z : Rˣ) (hq : (q:R)=2) (hz : (z:R)^2 = -12) :
    ∃ e : (N p R × N p R) ≃ (N p R × N p R), ∀ a,
      (equation a.1.val a.2.val = 0 ↔ (e a).1.val*(e a).2.val=0) ∧
      ((e a).1.val,(e a).2.val) = forward p z a.1.val a.2.val := by
  classical
  have h₂ : IsUnit (2:R) := hq ▸ q.isUnit
  choose s hs hi using lift_discriminant_spec (R:=R) hp z hz
  let c (x : N p R) := (leading_unit h₂ x).unit
  have hc (x : N p R) : (c x : R) = leading x.val := (leading_unit h₂ x).unit_spec
  let F (x : N p R) := affine ((s x)⁻¹*q*c x) (scale ((↑(s x)⁻¹:R)*(2+3*x.val)) x)
  let E : (N p R × N p R) ≃ (N p R × N p R) :=
    { toFun := fun a => (a.1, F a.1 a.2)
      invFun := fun a => (a.1, (F a.1).symm a.2)
      left_inv := fun _ => Prod.ext rfl ((F _).symm_apply_apply _)
      right_inv := fun _ => Prod.ext rfl ((F _).apply_symm_apply _) }
  refine ⟨E.trans (splitLinear q hq),?_⟩
  rintro ⟨x,y⟩
  let w := (F x y).val
  have hsw : (s x:R)*w = 2*leading x.val*y.val+linearTerm x.val := by
    change (s x:R)*(((↑(s x)⁻¹:R)*(q:R)*(c x:R))*y.val+((↑(s x)⁻¹:R)*(2+3*x.val))*x.val)=_
    rw [mul_add]
    simp only [←mul_assoc, Units.mul_inv,one_mul,hq,hc]
    unfold linearTerm
    ring
  have heq : (s x:R)^2*((w+x.val)*(w-x.val))=4*leading x.val * equation x.val y.val := by
    calc
      _ = ((s x:R)*w)^2-(s x:R)^2*x.val^2 := by ring
      _ = _ := by rw [hsw,hs,complete_square]
  have hunit : IsUnit (4*leading x.val) := by
    rw [show (4:R) = 2*2 by norm_num]
    exact (h₂.mul h₂).mul (leading_unit h₂ x)
  constructor
  · change equation x.val y.val = 0 ↔ (w+x.val)*(w-x.val)=0
    rw [← hunit.mul_right_eq_zero, ←heq]
    exact ((s x).isUnit.pow 2).mul_right_eq_zero
  · have hw : w = invRoot p z x.val*(2*leading x.val*y.val+linearTerm x.val) := by
      rw [←hi,←hsw,←mul_assoc,Units.inv_mul,one_mul]
    change (w+x.val,w-x.val) = _
    rw [hw]; rfl

theorem straighten (hp : 5 ≤ p) (q z : Rˣ) (hq : (q:R)=2) (hz : (z:R)^2 = -12) :
    ∃ e : (N p R × N p R) ≃ (N p R × N p R), ∀ a,
      equation a.1.val a.2.val = 0 ↔ (e a).1.val*(e a).2.val=0 := by
  obtain ⟨e, he⟩ := straighten_spec hp q z hq hz
  exact ⟨e,fun a => (he a).1⟩

/-- The abelian quotient and the truncated node have equivalent sets of
R-valued points, uniformly over all characteristic-p coefficient algebras. -/
theorem branch_points (hp : 5 ≤ p) (q z : Rˣ) (hq : (q:R)=2) (hz : (z:R)^2 = -12) :
    Nonempty ({a : N p R × N p R // equation a.1.val a.2.val=0} ≃
              {b : N p R × N p R // b.1.val*b.2.val=0}) := by
  obtain ⟨e,he⟩ := straighten hp q z hq hz
  exact ⟨e.subtypeEquiv he⟩

section Presentation
noncomputable section
variable (k : Type*) [Field k]

def relation (node : Bool) (x y : R) := if node then x*y else equation x y

def ideal (p : ℕ) (node : Bool) : Ideal (MvPolynomial Bool k) :=
  Ideal.span {MvPolynomial.X false ^ p, MvPolynomial.X true ^ p,
    relation node (MvPolynomial.X false) (MvPolynomial.X true)}

abbrev Presented (p : ℕ) (node : Bool) := MvPolynomial Bool k ⧸ ideal k p node

variable {k}
def gen (p : ℕ) (node : Bool) (i : Bool) : Presented k p node :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

theorem gen_pow (p : ℕ) (node i : Bool) : (gen p node i : Presented k p node)^p=0 := by
  rw [gen, ← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.subset_span
  cases i <;> simp

theorem gen_rel (p : ℕ) (node : Bool) :
    relation node (gen p node false : Presented k p node) (gen p node true)=0 := by
  have h : Ideal.Quotient.mk (ideal k p node)
      (relation node (MvPolynomial.X false) (MvPolynomial.X true)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  cases node <;> simpa only [gen,relation,Bool.false_eq_true,if_false,if_true,equation,
    map_add,map_mul,map_pow,map_one,map_ofNat] using h

def evalHom {A : Type*} [CommRing A] [Algebra k A] (p : ℕ) (node : Bool)
    (a b : N p A) (hab : relation node a.val b.val=0) : Presented k p node →ₐ[k] A := by
  let f : Bool → A := fun i => if i then b.val else a.val
  let ev := MvPolynomial.aeval (R:=k) f
  apply Ideal.Quotient.liftₐ (ideal k p node) ev
  change ideal k p node ≤ RingHom.ker ev.toRingHom
  apply Ideal.span_le.mpr
  intro g hg
  rcases hg with h|h|h
  · change ev g = 0
    rw [h]
    simp [ev,f,a.property]
  · change ev g = 0
    rw [h]
    simp [ev,f,b.property]
  · change ev g = 0
    rw [show g = relation node (MvPolynomial.X false) (MvPolynomial.X true) from h]
    cases node <;> simpa [ev,f,relation,equation] using hab

theorem eval_false {A : Type*} [CommRing A] [Algebra k A] (p : ℕ) (node : Bool)
    (a b : N p A) (hab : relation node a.val b.val=0) :
    evalHom (k:=k) p node a b hab (gen p node false)=a.val := by
  change MvPolynomial.aeval (R:=k) (fun i : Bool => if i then b.val else a.val) (MvPolynomial.X false) = _
  simp

theorem eval_true {A : Type*} [CommRing A] [Algebra k A] (p : ℕ) (node : Bool)
    (a b : N p A) (hab : relation node a.val b.val=0) :
    evalHom (k:=k) p node a b hab (gen p node true)=b.val := by
  change MvPolynomial.aeval (R:=k) (fun i : Bool => if i then b.val else a.val) (MvPolynomial.X true) = _
  simp

theorem generator_ext {A : Type*} [CommRing A] [Algebra k A] {p : ℕ} {node : Bool}
    (f g : Presented k p node →ₐ[k] A)
    (h₀ : f (gen p node false)=g (gen p node false))
    (h₁ : f (gen p node true)=g (gen p node true)) : f=g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  cases i
  · exact h₀
  · exact h₁

theorem presentation_nontrivial (p : ℕ) [Fact p.Prime] (node : Bool) :
    Nontrivial (Presented k p node) := by
  let o : N p k := ⟨0, zero_pow (Fact.out : p.Prime).ne_zero⟩
  have hh : relation node o.val o.val=0 := by cases node <;> simp [relation,equation,o]
  let f := evalHom (k:=k) p node o o hh
  exact nontrivial_of_ne 0 1 (fun h => zero_ne_one (show (0:k)=1 by simpa using congrArg f h))

private abbrev Pair (p : ℕ) (A : Type*) [CommRing A] := N p A × N p A

private def gens (p : ℕ) (node : Bool) : Pair p (Presented k p node) :=
  (⟨gen p node false,gen_pow p node false⟩,⟨gen p node true,gen_pow p node true⟩)

private def pairMap {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {p : ℕ} (f : A →ₐ[k] B) (a : Pair p A) : Pair p B :=
  (⟨f a.1.val,by rw [←map_pow,a.1.property,map_zero]⟩,
   ⟨f a.2.val,by rw [←map_pow,a.2.property,map_zero]⟩)

private theorem eval_pair {A : Type*} [CommRing A] [Algebra k A] (p : ℕ) (node : Bool)
    (a : Pair p A) (ha : relation node a.1.val a.2.val=0) :
    pairMap (evalHom (k:=k) p node a.1 a.2 ha) (gens p node)=a :=
  Prod.ext (Subtype.ext (eval_false ..)) (Subtype.ext (eval_true ..))

private theorem hom_eq_of_pair {A : Type*} [CommRing A] [Algebra k A] {p : ℕ} {node : Bool}
    (f g : Presented k p node →ₐ[k] A) (h : pairMap f (gens p node)=pairMap g (gens p node)) :
    f=g := generator_ext _ _ (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h)

private def scalarUnit (A : Type*) [CommRing A] [Algebra k A] (z : kˣ) : Aˣ :=
  Units.map (algebraMap k A).toMonoidHom z

private abbrev Raw {p : ℕ} {A : Type*} [CommRing A] (a : Pair p A) := (a.1.val,a.2.val)

private theorem branch_naturality {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {p : ℕ} (z : kˣ) (f : A →ₐ[k] B) (eA : Pair p A ≃ Pair p A) (eB : Pair p B ≃ Pair p B)
    (hA : ∀ a, Raw (eA a) = forward p (scalarUnit A z) a.1.val a.2.val)
    (hB : ∀ a, Raw (eB a) = forward p (scalarUnit B z) a.1.val a.2.val)
    (a : Pair p A) : pairMap f (eA a) = eB (pairMap f a) := by
  have h : Raw (pairMap f (eA a)) = Raw (eB (pairMap f a)) := by
    change (Prod.map f f (Raw (eA a))) = _
    rw [hA,hB]
    simp [forward,invRoot,leading,linearTerm,pairMap,scalarUnit,Units.coe_map_inv,map_ofNat]
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private theorem scalars_ok (A : Type*) [CommRing A] [Algebra k A] (q z : kˣ)
    (hq : (q:k)=2) (hz : (z:k)^2 = -12) :
    (scalarUnit A q : A) = 2 ∧ (scalarUnit A z : A)^2 = -12 := by
  constructor
  · change algebraMap k A (q:k)=2; rw [hq,map_ofNat]
  · change (algebraMap k A (z:k))^2 = -12
    rw [←map_pow,hz,map_neg,map_ofNat]

private theorem iso_of_natural {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {p : ℕ} (eA : Pair p A ≃ Pair p A) (eB : Pair p B ≃ Pair p B)
    (a : Pair p A) (b : Pair p B)
    (f : A →ₐ[k] B) (g : B →ₐ[k] A)
    (hf : pairMap f a = eB.symm b) (hg : pairMap g b=eA a)
    (nf : ∀ v, pairMap f (eA v)=eB (pairMap f v)) (ng : ∀ v,pairMap g (eB v)=eA (pairMap g v))
    (da : ∀ s t : A →ₐ[k] A, pairMap s a = pairMap t a → s=t)
    (db : ∀ s t : B →ₐ[k] B, pairMap s b = pairMap t b → s=t) : Nonempty (A ≃ₐ[k] B) := by
  apply Nonempty.intro
  apply AlgEquiv.ofAlgHom f g
  · apply db
    change pairMap f (pairMap g b) = b
    exact (congrArg (pairMap f) hg).trans
      ((nf a).trans ((congrArg eB hf).trans (eB.apply_symm_apply b)))
  · apply da
    change pairMap g (pairMap f a) = a
    apply eA.injective
    exact (ng (pairMap f a)).symm.trans
      ((congrArg (pairMap g) ((congrArg eB hf).trans (eB.apply_symm_apply b))).trans hg)

/-- Over a splitting coefficient field, the abelian augmentation-coordinate
algebra is isomorphic as an algebra to k[P,Q]/(P^p,Q^p,PQ). -/
theorem quotient_equiv (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 5 ≤ p)
    (q z : kˣ) (hq : (q:k)=2) (hz : (z:k)^2 = -12) :
    Nonempty (Presented k p false ≃ₐ[k] Presented k p true) := by
  classical
  let A := Presented k p false
  let B := Presented k p true
  letI : Nontrivial A := presentation_nontrivial (k:=k) p false
  letI : Nontrivial B := presentation_nontrivial (k:=k) p true
  letI : CharP A p := charP_of_injective_algebraMap' k A p
  letI : CharP B p := charP_of_injective_algebraMap' k B p
  have hA := scalars_ok A q z hq hz
  have hB := scalars_ok B q z hq hz
  obtain ⟨eA,heA⟩ := straighten_spec hp (scalarUnit A q) (scalarUnit A z) hA.1 hA.2
  obtain ⟨eB,heB⟩ := straighten_spec hp (scalarUnit B q) (scalarUnit B z) hB.1 hB.2
  let a := gens (k:=k) p false
  let b := gens (k:=k) p true
  have hg : relation true (eA a).1.val (eA a).2.val = 0 := (heA a).1.mp (gen_rel (k:=k) p false)
  have hf : relation false (eB.symm b).1.val (eB.symm b).2.val = 0 := by
    apply (heB _).1.mpr
    rw [Equiv.apply_symm_apply]
    exact gen_rel (k:=k) p true
  let f : A →ₐ[k] B := evalHom p false _ _ hf
  let g : B →ₐ[k] A := evalHom p true _ _ hg
  have hfa : pairMap f a = eB.symm b := eval_pair p false _ hf
  have hgb : pairMap g b = eA a := eval_pair p true _ hg
  have hnF := branch_naturality z f eA eB (fun v => (heA v).2) (fun v => (heB v).2)
  have hnG := branch_naturality z g eB eA (fun v => (heB v).2) (fun v => (heA v).2)
  exact iso_of_natural eA eB a b f g hfa hgb hnF hnG
    (fun s t => hom_eq_of_pair (node:=false) s t)
    (fun s t => hom_eq_of_pair (node:=true) s t)

theorem pair_augmentation_power {R : Type*} [CommRing R] {u v : R} (h : u*v=0) (n : ℕ) :
    (Ideal.span {u,v} : Ideal R)^(n+1) = Ideal.span {u^(n+1),v^(n+1)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1), ih, Ideal.span_pair_mul_span_pair]
    have h₁ : u^(n+1)*v=0 := by rw [pow_succ,mul_assoc,h,mul_zero]
    have h₂ : v^(n+1)*u=0 := by rw [pow_succ,mul_assoc,mul_comm v u,h,mul_zero]
    rw [h₁,h₂,←pow_succ,←pow_succ]
    simp [Ideal.span_insert, show (Ideal.span {(0:R)})=⊥ from Ideal.span_singleton_eq_bot.mpr rfl]

private def generators (p : ℕ) : Set (Bool →₀ ℕ) :=
  {Finsupp.single false p, Finsupp.single true p, Finsupp.single false 1 + Finsupp.single true 1}

private theorem node_monomials (p : ℕ) :
    ideal k p true = Ideal.span ((fun d => MvPolynomial.monomial d (1:k)) '' generators p) := by
  have cross : (MvPolynomial.X false * MvPolynomial.X true : MvPolynomial Bool k) =
      MvPolynomial.monomial (Finsupp.single false 1 + Finsupp.single true 1) 1 := by
    simp [MvPolynomial.X,MvPolynomial.monomial_mul]
  simp only [ideal, generators,relation,if_true, Set.image_insert_eq,
    Set.image_singleton, MvPolynomial.X_pow_eq_monomial, cross]

/-- The surviving monomials consist of the common constant and the positive pure powers. -/
def allowed (p : ℕ) : Set (Bool →₀ ℕ) :=
  {d | d false < p ∧ d true < p ∧ (d false = 0 ∨ d true = 0)}

private theorem not_allowed (p : ℕ) (d : Bool →₀ ℕ) :
    (∃ m ∈ generators p, m ≤ d) ↔ d ∉ allowed p := by
  have hm : Finsupp.single false 1 + Finsupp.single true 1 ≤ d ↔ 1 ≤ d false ∧ 1 ≤ d true := by
    constructor
    · intro h
      exact ⟨by simpa using h false, by simpa using h true⟩
    · intro h i
      cases i
      · simpa using h.1
      · simpa using h.2
  simp [generators,allowed,Finsupp.single_le_iff,hm]
  omega

theorem mem_node_ideal (p : ℕ) (g : MvPolynomial Bool k) :
    g ∈ ideal k p true ↔ ∀ d ∈ allowed p, MvPolynomial.coeff d g=0 := by
  rw [node_monomials, MvPolynomial.mem_ideal_span_monomial_image]
  simp only [not_allowed, MvPolynomial.mem_support_iff]
  constructor
  · intro h d hd
    by_contra hn
    exact h d hn hd
  · intro h d hd ha
    exact hd (h d ha)

def nodeNormalForm (p : ℕ) : Presented k p true ≃ₗ[k] (allowed p →₀ k) := by
  classical
  let L : MvPolynomial Bool k →ₗ[k] (allowed p →₀ k) :=
    Finsupp.lsubtypeDomain (allowed p)
  have hker : (ideal k p true).restrictScalars k = LinearMap.ker L := by
    ext g
    change g ∈ ideal k p true ↔ L g = 0
    rw [mem_node_ideal]
    constructor
    · intro h
      ext d
      exact h d.val d.property
    · intro h d hd
      exact DFunLike.congr_fun h ⟨d,hd⟩
  have hsur : Function.Surjective L := by
    intro a
    refine ⟨Finsupp.embDomain (Function.Embedding.subtype _) a,?_⟩
    ext d
    exact Finsupp.embDomain_apply _ _ _
  exact (Submodule.quotEquivOfEq _ _ hker).trans (L.quotKerEquivOfSurjective hsur)

def axisIndex (p : ℕ) (hp : 0<p) : Fin p ⊕ Fin (p-1) ≃ allowed p where
  toFun
    | .inl i => ⟨Finsupp.single false i.val,by
        simp [allowed,i.isLt,hp]⟩
    | .inr j => ⟨Finsupp.single true (j.val+1),by
        have hj := j.isLt
        simp [allowed,hp]; omega⟩
  invFun d := if ht : d.val true=0 then .inl ⟨d.val false,d.property.1⟩
    else .inr ⟨d.val true-1, by have hd := d.property.2.1; omega⟩
  left_inv := by
    rintro (i|j) <;> simp
  right_inv := by
    rintro ⟨d,hd⟩
    change d false < p ∧ d true < p ∧ (d false=0 ∨ d true=0) at hd
    by_cases ht : d true=0
    · simp only [dif_pos ht]
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      cases i <;> simp [ht]
    · simp only [dif_neg ht]
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      have hf := hd.2.2.resolve_right ht
      cases i <;> (simp [hf]; try omega)

theorem node_dimension (p : ℕ) (hp : 0<p) : Module.finrank k (Presented k p true) = 2*p-1 := by
  let e := axisIndex p hp
  letI := Fintype.ofEquiv _ e
  rw [(nodeNormalForm (k:=k) p).finrank_eq, Module.finrank_finsupp_self,
    ← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

theorem augmentation_dimension (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 5≤p)
    (q z : kˣ) (hq : (q:k)=2) (hz : (z:k)^2 = -12) :
    Module.finrank k (Presented k p false) = 2*p-1 := by
  obtain ⟨e⟩ := quotient_equiv p hp q z hq hz
  exact e.toLinearEquiv.finrank_eq.trans (node_dimension p (by omega))

/-- A primitive cubic direction in the residue field supplies all scalar
units used by the explicit branch splitting. -/
theorem quotient_equiv_of_cubic (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 5 ≤ p)
    (ω : k) (hω : ω^2+ω+1=0) :
    Nonempty (Presented k p false ≃ₐ[k] Presented k p true) := by
  have hn (a : ℕ) (ha : 0<a) (hb : a<p) : (a:k) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt ha hb ((CharP.cast_eq_zero_iff k p a).mp h)
  have h₂ : (2:k) ≠ 0 := hn 2 (by decide) (by omega)
  have h₃ : (3:k) ≠ 0 := hn 3 (by decide) (by omega)
  have hu : (2*(2*ω+1))^2 = -12 := by linear_combination 16*hω
  have hz : 2*(2*ω+1) ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hu
    have u : (2:k)^2*3=0 := by linear_combination hu
    exact (mul_ne_zero (pow_ne_zero _ h₂) h₃) u
  exact quotient_equiv p hp (Units.mk0 2 h₂) (Units.mk0 _ hz) rfl hu

end
end Presentation

end Heisenberg.AbelianLattice
