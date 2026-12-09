import Heisenberg.GraphCoords
import Mathlib.Algebra.MonoidAlgebra.Basic

namespace Heisenberg.GraphPresentation

open AbelianLattice Branches
noncomputable section
variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime]

abbrev Plane (p : ℕ) := ZMod p × ZMod p
abbrev Chain (k : Type*) [Field k] (p : ℕ) := AddMonoidAlgebra k (Plane p)

def point (k : Type*) [Field k] (v : Plane p) : (Chain k p)ˣ where
  val := AddMonoidAlgebra.single v 1
  inv := AddMonoidAlgebra.single (-v) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul,
    AddMonoidAlgebra.one_def]
  inv_val := by rw [AddMonoidAlgebra.single_mul_single,neg_add_cancel,one_mul,
    AddMonoidAlgebra.one_def]

theorem point_pow (v : Plane p) (n : ℕ) :
    (point k v : Chain k p)^n = (point k (n • v) : Chain k p) := by
  change (AddMonoidAlgebra.single v (1:k) : Chain k p)^n = AddMonoidAlgebra.single (n • v) 1
  rw [AddMonoidAlgebra.single_pow,one_pow]

def α (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] := point k ((1,0) : Plane p)
def β (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] := point k ((0,1) : Plane p)

/-- The signed Laplacian in the actual group algebra of the abelian quotient. -/
def signed (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] : Chain k p :=
  let a := α k p
  let b := β k p
  (a:Chain k p) + (↑a⁻¹:Chain k p) + b + (↑b⁻¹:Chain k p) +
    (a:Chain k p)*b + (↑a⁻¹:Chain k p)*(↑b⁻¹:Chain k p)-6

def J (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] := Ideal.span {signed k p}
abbrev B (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] := Chain k p ⧸ J k p

def quot (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] :=
  Ideal.Quotient.mkₐ k (J k p)

theorem point_coordinates (v : Plane p) :
    (point k v : Chain k p) = (α k p : Chain k p)^v.1.val * (β k p : Chain k p)^v.2.val := by
  rw [α,β,point_pow,point_pow]
  have h (a b : Plane p) :
      (point k a : Chain k p) * (point k b : Chain k p) = (point k (a+b) : Chain k p) := by
    change (AddMonoidAlgebra.single a (1:k) : Chain k p) * AddMonoidAlgebra.single b 1 = AddMonoidAlgebra.single (a+b) 1
    rw [AddMonoidAlgebra.single_mul_single,one_mul]
  rw [h]
  have he : v.1.val • ((1,0):Plane p) + v.2.val • ((0,1):Plane p) = v := by
    ext <;> simp [nsmul_eq_mul]
  rw [he]

theorem clears :
    (α k p : Chain k p)*β k p*signed k p =
      equation ((α k p : Chain k p)-1) ((β k p : Chain k p)-1) :=
  cleared_laplacian _ _

variable [CharP k p]

private theorem point_nil (v : Plane p) :
    ((point k v : Chain k p)-1)^p=0 := by
  letI : CharP (Chain k p) p := charP_of_injective_algebraMap' k _ p
  rw [AbelianLattice.sub_pow_char,point_pow,one_pow,
    show p • v=0 by ext <;> simp [nsmul_eq_mul]]
  change (AddMonoidAlgebra.single 0 (1:k) : Chain k p) - 1 = 0
  rw [←AddMonoidAlgebra.one_def,sub_self]

private theorem cyclic_power {R : Type*} [CommRing R] {a : R} (h : a^p=1) (i j : ZMod p) :
    a^(i+j).val=a^i.val*a^j.val := by
  rw [ZMod.val_add,←pow_add]
  conv_rhs => rw [←Nat.mod_add_div (i.val+j.val) p,pow_add,pow_mul,h,one_pow,mul_one]

private def translations (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Multiplicative (Plane p) →* A k p where
  toFun v := (1+xGen k p)^v.toAdd.1.val * (1+yGen k p)^v.toAdd.2.val
  map_one' := by
    change (1+xGen k p)^(0:ZMod p).val * (1+yGen k p)^(0:ZMod p).val=1
    simp
  map_mul' v w := by
    letI : Nontrivial (A k p) := presentation_nontrivial p false
    letI : CharP (A k p) p := charP_of_injective_algebraMap' k _ p
    have hx : (1+xGen k p)^p=1 := by
      rw [AbelianLattice.add_pow_char,one_pow,xGen,gen_pow,add_zero]
    have hy : (1+yGen k p)^p=1 := by
      rw [AbelianLattice.add_pow_char,one_pow,yGen,gen_pow,add_zero]
    change (1+xGen k p)^(v.toAdd.1+w.toAdd.1).val *
      (1+yGen k p)^(v.toAdd.2+w.toAdd.2).val=_
    rw [cyclic_power hx,cyclic_power hy,mul_mul_mul_comm]

/-- Evaluation sends a graph delta-function to its translation monomial. -/
def evaluate (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Chain k p →ₐ[k] A k p :=
  AddMonoidAlgebra.lift k (Plane p) (A k p) (translations k p)

theorem evaluate_point (v : Plane p) :
    evaluate k p (point k v)= (1+xGen k p)^v.1.val * (1+yGen k p)^v.2.val := by
  change evaluate k p (AddMonoidAlgebra.single v 1)=_
  rw [evaluate,AddMonoidAlgebra.lift_single,one_smul]
  rfl

theorem evaluate_α : evaluate k p (α k p)=1+xGen k p := by
  rw [α,evaluate_point]
  simp [ZMod.val_one'' (Fact.out : p.Prime).ne_one]

theorem evaluate_β : evaluate k p (β k p)=1+yGen k p := by
  rw [β,evaluate_point]
  simp [ZMod.val_one'' (Fact.out : p.Prime).ne_one]

theorem evaluate_signed : evaluate k p (signed k p)=0 := by
  have h := congrArg (evaluate k p) (clears (k:=k) (p:=p))
  have hu := ((α k p).isUnit.mul (β k p).isUnit).map (evaluate k p)
  apply hu.mul_right_inj.mp
  rw [←map_mul,mul_zero]
  exact h.trans (by
    simpa [equation,evaluate_α,evaluate_β,xGen,yGen,add_sub_cancel_left] using (gen_rel (k:=k) p false :
      equation (gen p false false : A k p) (gen p false true)=0))

def descend (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    B k p →ₐ[k] A k p := by
  apply Ideal.Quotient.liftₐ (J k p) (evaluate k p)
  change J k p ≤ RingHom.ker (evaluate k p).toRingHom
  exact (Ideal.span_singleton_le_iff_mem _).mpr evaluate_signed

theorem descend_quot (a : Chain k p) : descend k p (quot k p a) = evaluate k p a := rfl

private def coord (k : Type*) [Field k] (v : Plane p) [CharP k p] : N p (B k p) :=
  ⟨quot k p ((point k v : Chain k p)-1),by rw [←map_pow,point_nil,map_zero]⟩

private theorem coord_relation :
    relation false (coord k ((1,0):Plane p)).val (coord k ((0,1):Plane p)).val=0 := by
  have hj : quot k p (signed k p)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hs : quot k p ((α k p : Chain k p)*β k p*signed k p)=0 := by rw [map_mul,hj,mul_zero]
  rw [clears] at hs
  simpa [relation,coord,α,β,equation] using hs

def inverse (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    A k p →ₐ[k] B k p :=
  evalHom p false (coord k ((1,0):Plane p)) (coord k ((0,1):Plane p)) coord_relation

theorem inverse_x : inverse k p (xGen k p)=quot k p ((α k p : Chain k p)-1) :=
  eval_false _ _ _ _ _

theorem inverse_y : inverse k p (yGen k p)=quot k p ((β k p : Chain k p)-1) :=
  eval_true _ _ _ _ _

/-- The group algebra modulo the actual six-step Laplacian is precisely the
two-variable characteristic-p algebra, with the original axes retained. -/
def equivalence (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    B k p ≃ₐ[k] A k p := by
  apply AlgEquiv.ofAlgHom (descend k p) (inverse k p)
  · apply generator_ext
    · change descend k p (inverse k p (xGen k p)) = xGen k p
      rw [inverse_x,descend_quot,map_sub,evaluate_α,map_one,add_sub_cancel_left]
    · change descend k p (inverse k p (yGen k p)) = yGen k p
      rw [inverse_y,descend_quot,map_sub,evaluate_β,map_one,add_sub_cancel_left]
  · apply Ideal.Quotient.algHom_ext
    apply AddMonoidAlgebra.algHom_ext
    intro v
    change inverse k p (descend k p (quot k p (point k v)))=quot k p (point k v)
    rw [descend_quot,evaluate_point,map_mul,map_pow,map_pow,map_add,map_add,
      inverse_x,inverse_y,map_sub,map_sub,map_one,map_one,show ∀ q : B k p, 1 + (q-1) = q from fun q => by abel,
      show ∀ q : B k p, 1 + (q-1) = q from fun q => by abel,
      point_coordinates,map_mul,map_pow,map_pow]

/-- Coefficients on the graph, identified with the finite group ring. -/
def coefficients (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] :
    Chain k p ≃ₗ[k] (Plane p → k) :=
  Finsupp.linearEquivFunOnFinite k k (Plane p)

/-- The signed six-term operator on functions over any field. -/
def lap (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] : Module.End k (Plane p → k) where
  toFun g v := 6*g v - (g (v.1+1,v.2) + g (v.1,v.2+1) + g (v.1+1,v.2+1) +
    g (v.1-1,v.2) + g (v.1,v.2-1) + g (v.1-1,v.2-1))
  map_add' f g := by ext v; simp only [Pi.add_apply]; ring
  map_smul' n f := by ext v; simp; ring

omit [CharP k p] in
theorem lap_as_product (g : Chain k p) :
    coefficients k p (signed k p*g) = -lap k p (coefficients k p g) := by
  have hm : (6:Chain k p)*g = (6:ℕ) • g := by rw [nsmul_eq_mul,Nat.cast_ofNat]
  have ha (u v : Chain k p) (a : Plane p) : (u+v) a=u a+v a := rfl
  have hb (u v : Chain k p) (a : Plane p) : (u-v) a=u a-v a := rfl
  have hs (u : Chain k p) (a : Plane p) : ((6:ℕ) • u) a = (6:ℕ) • (u a) := rfl
  funext v
  obtain ⟨x,y⟩ := v
  change (signed k p*g) (x,y)= -(6*g (x,y) -
    (g (x+1,y) + g (x,y+1) + g (x+1,y+1) + g (x-1,y) + g (x,y-1) + g (x-1,y-1)))
  simp only [signed,sub_mul,add_mul,hm,α,β,point,Units.val_mk,Units.inv_mk,
    AddMonoidAlgebra.single_mul_single,ha,hb,hs,AddMonoidAlgebra.single_mul_apply]
  simp [nsmul_eq_mul,sub_eq_add_neg,add_comm]
  rw [show (1 : Plane p)+(x,y)=(1+x,1+y) from rfl,
    show (-1 : Plane p)+(x,y)=(-1+x,-1+y) from rfl]
  ring

/-- Reduction to the intrinsic quotient, without choosing a branch or a basis. -/
def chart (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    (Plane p → k) →ₗ[k] A k p :=
  (evaluate k p).toLinearMap.comp (coefficients k p).symm.toLinearMap

theorem chart_coefficients (g : Chain k p) :
    chart k p (coefficients k p g)=evaluate k p g := by
  change evaluate k p ((coefficients k p).symm (coefficients k p g)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem chart_surjective : Function.Surjective (chart k p) := by
  intro a
  obtain ⟨b,rfl⟩ := (equivalence k p).surjective a
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨coefficients k p c,chart_coefficients c⟩

theorem chart_kernel : LinearMap.ker (chart k p) = LinearMap.range (lap k p) := by
  ext f
  obtain ⟨g,rfl⟩ := (coefficients k p).surjective f
  rw [LinearMap.mem_ker,chart_coefficients]
  change equivalence k p (quot k p g)=0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff]
  change Ideal.Quotient.mk (J k p) g = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,J,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨-coefficients k p w,by rw [lap_as_product,map_neg]⟩
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := (coefficients k p).surjective w
    refine ⟨-v, (coefficients k p).injective ?_⟩
    rw [mul_neg,map_neg,lap_as_product,neg_neg,hw]

/-- The difference used in the moment calculation and in the coisotropy
argument acts by the original horizontal generator of the polynomial algebra. -/
def shift (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] : Module.End k (Plane p → k) where
  toFun f v := f (v-(1,0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chart_shift (f : Plane p → k) :
    chart k p (shift k p f) = (1+xGen k p)*chart k p f := by
  obtain ⟨g,rfl⟩ := (coefficients k p).surjective f
  have he : shift k p (coefficients k p g) = coefficients k p ((α k p : Chain k p)*g) := by
    funext v
    change g (v-(1,0)) = ((AddMonoidAlgebra.single (1,0) (1:k):Chain k p)*g) v
    rw [AddMonoidAlgebra.single_mul_apply,one_mul,sub_eq_add_neg,add_comm]
  rw [he,chart_coefficients,chart_coefficients,map_mul,evaluate_α]

theorem chart_difference (f : Plane p → k) :
    chart k p (shift k p f - f) = xGen k p * chart k p f := by
  rw [map_sub,chart_shift,add_mul,one_mul,add_sub_cancel_left]

end
end Heisenberg.GraphPresentation
