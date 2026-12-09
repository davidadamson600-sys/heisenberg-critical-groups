import Heisenberg.Green

namespace Heisenberg.CentralDifferences

open Lattice
variable {p : ℕ} [Fact p.Prime]

abbrev Plane (p : ℕ) := ZMod p × ZMod p

/-- Sum the coefficients along the central fibres. -/
def forget (p : ℕ) [Fact p.Prime] : (Vertex p → ℤ) →ₗ[ℤ] (Plane p → ℤ) where
  toFun f v := ∑ z, f (v.1,v.2,z)
  map_add' f g := by ext v; simp [Finset.sum_add_distrib]
  map_smul' n f := by ext v; simp [Finset.mul_sum]

/-- A section of the underlying integral coefficient lattices. -/
def onPlane (p : ℕ) [Fact p.Prime] : (Plane p → ℤ) →ₗ[ℤ] (Vertex p → ℤ) where
  toFun g v := if v.2.2=0 then g (v.1,v.2.1) else 0
  map_add' f g := by ext v; by_cases hv : v.2.2=0 <;> simp [hv]
  map_smul' n f := by ext v; by_cases hv : v.2.2=0 <;> simp [hv]

theorem forget_section (g : Plane p → ℤ) : forget p (onPlane p g) = g := by
  ext v
  simp [forget,onPlane]

theorem preserves_total (f : Vertex p → ℤ) : total (forget p f) = total f := by
  simp only [total,forget,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type]

theorem lifts_total (g : Plane p → ℤ) : total (onPlane p g) = total g := by
  rw [←preserves_total,forget_section]

theorem projects_divisors : (DivZero (Vertex p)).map (forget p) = DivZero (Plane p) := by
  ext g
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (preserves_total f).trans hf
  · intro hg
    exact ⟨onPlane p g,(lifts_total g).trans hg,forget_section g⟩

/-- Right translation by the centre minus the identity. -/
def diff (p : ℕ) [Fact p.Prime] : Module.End ℤ (Vertex p → ℤ) where
  toFun f v := f (v.1,v.2.1,v.2.2+1)-f v
  map_add' f g := by ext v; simp only [Pi.add_apply]; abel
  map_smul' n f := by ext v; simp [mul_sub]

theorem forget_diff (f : Vertex p → ℤ) : forget p (diff p f)=0 := by
  ext v
  change (∑ z, (f (v.1,v.2,z+1)-f (v.1,v.2,z)))=0
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun z => f (v.1,v.2,z))

def primitive (f : Vertex p → ℤ) (v : Vertex p) : ℤ :=
  ∑ i ∈ Finset.range v.2.2.val, f (v.1,v.2.1,(i:ZMod p))

private theorem primitive_step (f : Vertex p → ℤ) (x y z : ZMod p) (hz : z≠ -1) :
    diff p (primitive f) (x,y,z) = f (x,y,z) := by
  have hlt : z.val+1<p := by
    have hb := z.val_lt
    by_contra h
    have he : z.val+1=p := by omega
    apply hz
    apply eq_neg_of_add_eq_zero_left
    simpa using congrArg (fun n : ℕ => (n:ZMod p)) he
  change (∑ i ∈ Finset.range (z+1).val, f (x,y,(i:ZMod p))) -
    (∑ i ∈ Finset.range z.val, f (x,y,(i:ZMod p)))=f (x,y,z)
  rw [ZMod.val_add_of_lt (by simpa [ZMod.val_one] using hlt),ZMod.val_one,
    Finset.sum_range_succ,ZMod.natCast_zmod_val]
  abel

/-- No denominators are needed to recover a primitive of a fibrewise
zero-sum vector. The missing wraparound equation follows by summation. -/
theorem primitive_exact (f : Vertex p → ℤ) (hf : forget p f=0) :
    diff p (primitive f)=f := by
  let h := diff p (primitive f)-f
  have hh : forget p h=0 := by rw [show h=_ from rfl,map_sub,forget_diff,hf,sub_zero]
  have outside (x y z : ZMod p) (hz : z≠ -1) : h (x,y,z)=0 :=
    sub_eq_zero.mpr (primitive_step f x y z hz)
  apply sub_eq_zero.mp
  change h=0
  funext v
  obtain ⟨x,y,z⟩ := v
  by_cases hz : z= -1
  · subst z
    have hs : (∑ r, h (x,y,r))=0 := congrFun hh (x,y)
    rw [Finset.sum_eq_single (-1 : ZMod p) (fun r _ hr => outside x y r hr) (by simp)] at hs
    exact hs
  · exact outside x y z hz

theorem integer_exact : LinearMap.ker (forget p) = LinearMap.range (diff p) := by
  ext f
  constructor
  · intro hf
    exact ⟨primitive f,primitive_exact f hf⟩
  · rintro ⟨g,rfl⟩
    exact forget_diff g

/-- The untwisted triangular-lattice Laplacian on the abelian quotient. -/
def base (p : ℕ) [Fact p.Prime] : Module.End ℤ (Plane p → ℤ) where
  toFun g v := 6*g v - (g (v.1+1,v.2) + g (v.1,v.2+1) + g (v.1+1,v.2+1) +
    g (v.1-1,v.2) + g (v.1,v.2-1) + g (v.1-1,v.2-1))
  map_add' f g := by ext v; simp only [Pi.add_apply]; ring
  map_smul' n f := by ext v; simp; ring

/-- Intertwining the integer Laplacians, including the twisting step. -/
theorem forget_lap (hp : 5≤p) (t : ZMod p) (f : Vertex p → ℤ) :
    forget p ((laplacian p t).mulVecLin f)=base p (forget p f) := by
  have shift (a b c : ZMod p) : (∑ z, f (a,b,z+c)) = ∑ z, f (a,b,z) :=
    Equiv.sum_comp (Equiv.addRight c) (fun z => f (a,b,z))
  ext v
  obtain ⟨x,y⟩ := v
  simp [forget,base,Matrix.mulVecLin_apply,lapValue_eq hp,lapValue_sixTerm,
    sixTerm,stepA,stepB,stepC,backA,backB,backC,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,←Finset.mul_sum,sub_eq_add_neg,add_assoc,shift]

/-- The graph relation and the p-fold multiples of degree-zero divisors.
This is a submodule of the full coefficient lattice so its quotient also
retains the total-degree coordinate. -/
def relations {ι : Type*} [Fintype ι] (p : ℕ) (L : Module.End ℤ (ι → ℤ)) :
    Submodule ℤ (ι → ℤ) := LinearMap.range L ⊔ (DivZero ι).map (p • LinearMap.id)

abbrev relH (t : ZMod p) := relations p (laplacian p t).mulVecLin
abbrev relB (p : ℕ) [Fact p.Prime] := relations p (base p)

theorem projects_relations (hp : 5≤p) (t : ZMod p) :
    (relH t).map (forget p) = relB p := by
  unfold relH relB relations
  rw [Submodule.map_sup]
  congr 1
  · ext g
    constructor
    · rintro ⟨_,⟨f,rfl⟩,rfl⟩
      exact ⟨forget p f,(forget_lap hp t f).symm⟩
    · rintro ⟨h,rfl⟩
      exact ⟨_,⟨onPlane p h,rfl⟩,by rw [forget_lap hp,forget_section]⟩
  · ext g
    constructor
    · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
      refine ⟨forget p f,(preserves_total f).trans hf,?_⟩
      change p • forget p f = forget p (p • f)
      rw [map_nsmul]
    · rintro ⟨h,hh,rfl⟩
      refine ⟨_,⟨onPlane p h,(lifts_total h).trans hh,rfl⟩,?_⟩
      change forget p (p • onPlane p h)=p • h
      rw [map_nsmul,forget_section]

abbrev HQuot (t : ZMod p) := (Vertex p → ℤ) ⧸ relH t
abbrev BQuot (p : ℕ) [Fact p.Prime] := (Plane p → ℤ) ⧸ relB p

def projection (hp : 5≤p) (t : ZMod p) : HQuot t →ₗ[ℤ] BQuot p :=
  (relH t).mapQ (relB p) (forget p)
    (Submodule.map_le_iff_le_comap.mp (projects_relations hp t).le)

def differences (t : ZMod p) := (relH t).mkQ.comp (diff p)

theorem projection_onto (hp : 5≤p) (t : ZMod p) : Function.Surjective (projection hp t) := by
  intro x
  obtain ⟨g,rfl⟩ := (relB p).mkQ_surjective x
  refine ⟨(relH t).mkQ (onPlane p g),?_⟩
  exact congrArg (relB p).mkQ (forget_section g)

/-- Modulo p-fold divisors and Laplacian relations, the kernel of
projection still consists precisely of classes of central differences. -/
theorem projection_kernel (hp : 5≤p) (t : ZMod p) :
    LinearMap.ker (projection hp t) = LinearMap.range (differences t) := by
  ext z
  constructor
  · intro hz
    obtain ⟨f,rfl⟩ := (relH t).mkQ_surjective z
    have hm : forget p f ∈ relB p := (Submodule.Quotient.mk_eq_zero _).mp hz
    rw [←projects_relations hp t] at hm
    obtain ⟨g,hg,he⟩ := hm
    have hfg : forget p (f-g) = 0 := by rw [map_sub,he,sub_self]
    refine ⟨primitive (f-g),?_⟩
    change (relH t).mkQ (diff p (primitive (f-g))) = (relH t).mkQ f
    have hzero : (relH t).mkQ g=0 := (Submodule.Quotient.mk_eq_zero _).mpr hg
    rw [primitive_exact _ hfg,map_sub,hzero,sub_zero]
  · rintro ⟨g,rfl⟩
    change (relB p).mkQ (forget p (diff p g))=0
    rw [forget_diff,map_zero]

/-- This applies in particular to the radical of the highest inverse layer
inside the degree-zero part of the abelian quotient. -/
def toSubspace (hp : 5≤p) (t : ZMod p) (U : Submodule ℤ (BQuot p)) :
    U.comap (projection hp t) →ₗ[ℤ] U :=
  ((projection hp t).comp (U.comap (projection hp t)).subtype).codRestrict U
    (fun x => x.property)

theorem toSubspace_onto (hp : 5≤p) (t : ZMod p) (U : Submodule ℤ (BQuot p)) :
    Function.Surjective (toSubspace hp t U) := by
  intro x
  obtain ⟨y,hy⟩ := projection_onto hp t x.val
  exact ⟨⟨y,show projection hp t y ∈ U by rw [hy]; exact x.property⟩,Subtype.ext hy⟩

theorem toSubspace_kernel (hp : 5≤p) (t : ZMod p) (U : Submodule ℤ (BQuot p)) :
    (LinearMap.ker (toSubspace hp t U)).map (U.comap (projection hp t)).subtype =
    LinearMap.range (differences t) := by
  rw [←projection_kernel hp t]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact congrArg Subtype.val (show toSubspace hp t U x=0 from hx)
  · intro hy
    have hz : projection hp t y=0 := hy
    exact ⟨⟨y,show projection hp t y ∈ U by rw [hz]; exact U.zero_mem⟩,Subtype.ext hz,rfl⟩

end Heisenberg.CentralDifferences
