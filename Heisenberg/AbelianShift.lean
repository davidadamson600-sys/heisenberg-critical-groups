import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Heisenberg.AbelianShift

open Module LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Repeated application of a difference operator with at most two generators
in its cokernel adds at most two dimensions to its kernel at each step. -/
theorem kernel_bound (T : End k V) (hk : finrank k (ker T) ≤ 2) (j : ℕ) :
    finrank k (ker (T^j)) ≤ 2*j := by
  induction j with
  | zero => simp [show ker (1:End k V) = ⊥ from LinearMap.ker_id]
  | succ j ih =>
    let W := ker (T^(j+1))
    let f := (T^j).comp W.subtype
    have him : range f ≤ ker T := by
      rintro _ ⟨x,rfl⟩
      change T ((T^j) x.val) = 0
      have he : (T^(j+1)) x.val=0 := x.property
      rw [pow_succ'] at he
      exact he
    let g := W.subtype.comp (ker f).subtype
    have hg : Function.Injective g := fun x y h => Subtype.ext (Subtype.ext h)
    have hle : range g ≤ ker (T^j) := by
      rintro _ ⟨x,rfl⟩
      exact x.property
    have h₁ := (Submodule.finrank_mono him).trans hk
    have h₂ : finrank k (ker f) ≤ 2*j := by
      rw [(LinearEquiv.ofInjective g hg).finrank_eq]
      exact (Submodule.finrank_mono hle).trans ih
    have h := f.finrank_range_add_finrank_ker
    change finrank k W ≤ 2*(j+1)
    omega

/-- Dimension saturation forces the two maximal Jordan chains, without
choosing a Jordan basis or a splitting field. -/
theorem kernel_eq_range (T : End k V) (n : ℕ) (hn : T^n=0)
    (hd : finrank k V=2*n) (hk : finrank k (ker T)≤2) (j : ℕ) (hj : j≤n) :
    ker (T^j) = range (T^(n-j)) ∧ finrank k (ker (T^j))=2*j := by
  have hle : range (T^(n-j)) ≤ ker (T^j) := by
    rintro _ ⟨x,rfl⟩
    change (T^j * T^(n-j)) x = 0
    rw [←pow_add,Nat.add_sub_of_le hj,hn,zero_apply]
  have hu := kernel_bound T hk j
  have hv := kernel_bound T hk (n-j)
  have hdim := (T^(n-j)).finrank_range_add_finrank_ker
  have hl := Submodule.finrank_mono hle
  exact ⟨(Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm,by omega⟩

/-- A prescribed codimension determines the entire filtration subspace
once it contains the corresponding power of the difference operator. -/
theorem identify_range (T : End k V) (n : ℕ) (hn : T^n=0)
    (hd : finrank k V=2*n) (hk : finrank k (ker T)≤2) (j : ℕ) (hj : j≤n)
    (W : Submodule k V) (hW : range (T^j) ≤ W)
    (hc : finrank k W + 2*j=finrank k V) : W=range (T^j) := by
  have h := (kernel_eq_range T n hn hd hk j hj).2
  have he := (T^j).finrank_range_add_finrank_ker
  exact (Submodule.eq_of_le_of_finrank_eq hW (by omega)).symm

/-- If 1+T is an isometry, orthogonality to the j-th difference image
forces membership in the kernel of T^j. -/
theorem orthogonal_difference (T : End k V) (P : V ≃ₗ[k] (V →ₗ[k] k))
    (hisom : ∀ x y, P (x + T x) (y + T y)=P x y) (j : ℕ) (v : V)
    (hv : ∀ h ∈ range (T^j), P v h=0) : (T^j) v = 0 := by
  let S := (1:End k V)+T
  have hi : Function.Injective S := by
    intro x y h
    apply P.injective
    ext z
    change x+T x = y+T y at h
    rw [←hisom x z,h,hisom]
  have hs := LinearMap.injective_iff_surjective.mp hi
  have adj (x y : V) : P (T x) (y+T y) = -P x (T y) := by
    have h := hisom x y
    rw [P.map_add,LinearMap.add_apply,(P x).map_add] at h
    exact eq_neg_of_add_eq_zero_left (by
      rw [add_comm]
      exact add_left_cancel (show P x y + (P x (T y) + P (T x) (y+T y)) = P x y + 0 by
        rw [←add_assoc,h,add_zero]))
  induction j generalizing v with
  | zero =>
    rw [pow_zero,Module.End.one_apply]
    apply P.injective
    ext x
    rw [map_zero,LinearMap.zero_apply]
    exact hv x ⟨x,by simp⟩
  | succ j ih =>
    rw [pow_succ]
    apply ih (T v)
    rintro x ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := hs y
    change z+T z=y at hz
    have hcomm : (T^j) (T z) = T ((T^j) z) := by
      change ((T^j)*T) z=(T*(T^j)) z
      rw [←pow_succ,←pow_succ']
    rw [←hz,map_add,hcomm,adj,hv _ ⟨z,by rw [pow_succ']; rfl⟩,neg_zero]

/-- The numerical coisotropy bound of Section 7 using just one translation
difference. This argument works over the residue field before scalar extension. -/
theorem coisotropic_difference (T : End k V) (P : V ≃ₗ[k] (V →ₗ[k] k))
    (hisom : ∀ x y, P (x + T x) (y + T y)=P x y)
    (n : ℕ) (hn : T^n=0) (hd : finrank k V=2*n) (hk : finrank k (ker T)≤2)
    (j : ℕ) (hj : 2*j≤n) :
    ∀ v, (∀ h ∈ range (T^j), P v h=0) → v ∈ range (T^j) := by
  intro v hv
  have hm : v ∈ ker (T^j) := orthogonal_difference T P hisom j v hv
  rw [(kernel_eq_range T n hn hd hk j (by omega)).1] at hm
  obtain ⟨x,rfl⟩ := hm
  refine ⟨(T^(n-j-j)) x,?_⟩
  change (T^j*T^(n-j-j)) x = _
  rw [←pow_add,Nat.add_sub_of_le (by omega : j≤n-j)]

end Heisenberg.AbelianShift
