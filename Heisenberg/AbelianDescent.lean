import Heisenberg.AbelianIntegral

namespace Heisenberg.AbelianPairing

open InversePairing

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

section Descent

variable {X U W : Type*} [AddCommGroup X] [AddCommGroup U] [AddCommGroup W]
  [Module (ZMod p) U] [Module (ZMod p) W]

private theorem smul_of_add (f : U → W) (hf : ∀ x y, f (x+y) = f x + f y)
    (a : ZMod p) (x : U) : f (a • x) = a • f x := by
  have h := map_nsmul (AddMonoidHom.mk' f hf) a.val x
  rw [←Nat.cast_smul_eq_nsmul (ZMod p),←Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_zmod_val] at h
  exact h

/-- Factoring an integral homomorphism through a surjection onto a
prime-field vector space already produces a linear map. -/
theorem factor_add (q : X →ₗ[ℤ] U) (hq : Function.Surjective q)
    (f : X →ₗ[ℤ] W) (hf : ∀ x, q x=0 → f x=0) :
    ∃ g : U →ₗ[ZMod p] W, ∀ x, g (q x)=f x := by
  let e := q.quotKerEquivOfSurjective hq
  let g := ((LinearMap.ker q).liftQ f (fun x hx => hf x hx)).comp e.symm.toLinearMap
  refine ⟨⟨g.toAddHom,smul_of_add g g.map_add⟩,?_⟩
  intro x
  change ((LinearMap.ker q).liftQ f (fun x hx => hf x hx)) (e.symm (e ((LinearMap.ker q).mkQ x))) = _
  rw [e.symm_apply_apply]
  rfl

/-- A rational p-integral pairing on an integral lattice descends to a
perfect form on the prescribed quotient exactly when its residue radical
is the kernel of the quotient map. -/
theorem perfect_descent [FiniteDimensional (ZMod p) U]
    (q : X →ₗ[ℤ] U) (hq : Function.Surjective q) (B : X → X → K)
    (hs : ∀ x y, B x y=B y x) (ha : ∀ x y z, B (x+y) z=B x z+B y z)
    (hi : ∀ x y, ∃ u : ZMod p, Reduces (B x y) u)
    (hr : ∀ x, (∀ y, Reduces (B y x) (0:ZMod p)) ↔ q x=0) :
    ∃ P : U ≃ₗ[ZMod p] (U →ₗ[ZMod p] ZMod p), ∀ x y, Reduces (B x y) (P (q x) (q y)) := by
  choose r h using hi
  have rs (x y : X) : r x y=r y x := (h x y).unique (by rw [hs]; exact h y x)
  have ra (x y z : X) : r (x+y) z=r x z+r y z :=
    (h _ _).unique (by rw [ha]; exact (h x z).add (h y z))
  have compat (x y z : X) (he : q x=q y) : r x z=r y z := by
    have hz := (hr (x-y)).mpr (by rw [map_sub,he,sub_self]) z
    have hv : r (x-y) z=0 := (rs _ _).trans ((h _ _).unique hz)
    simpa [hv] using ra (x-y) y z
  let s := Function.surjInv hq
  have sq (a : U) : q (s a)=a := Function.surjInv_eq hq _
  let R (a b : U) := r (s a) (s b)
  have S (a b : U) : R a b=R b a := rs _ _
  have A (a b c : U) : R (a+b) c=R a c+R b c := by
    exact (compat (s (a+b)) (s a+s b) (s c) (by rw [map_add,sq,sq,sq])).trans (ra _ _ _)
  have A' (a b c : U) : R a (b+c)=R a b+R a c := by rw [S,A,S b,S c]
  let P := LinearMap.mk₂ (ZMod p) R A
    (fun a u v => smul_of_add (fun x => R x v) (fun x y => A x y v) a u)
    A' (fun a u v => smul_of_add (R u) (A' u) a v)
  have hp (x y : X) : Reduces (B x y) (P (q x) (q y)) := by
    change Reduces _ (r (s (q x)) (s (q y)))
    rw [compat _ x _ (sq _),rs,compat _ y _ (sq _),rs]
    exact h x y
  have inj : Function.Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    intro a he
    obtain ⟨x,rfl⟩ := hq a
    apply (hr x).mp
    intro y
    rw [hs]
    simpa [he] using hp x y
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank (ZMod p) U=Module.finrank (ZMod p) (U →ₗ[ZMod p] ZMod p)
      from Subspace.dual_finrank_eq.symm)).mp inj
  exact ⟨LinearEquiv.ofBijective P ⟨inj,onto⟩,hp⟩

end Descent

/-- The unscaled inverse on integral degree-zero divisors is symmetric. -/
theorem base_symm (hp : 5≤p) (v w : Div p) :
    basePairing (values (K:=K) v) (values w)=basePairing (values w) (values v) := by
  have h := base_symmetric hp (basePotential (values (K:=K) v)) (basePotential (values w))
  rw [(abelian_inverse_spec hp _ (values_sum v)).2,
    (abelian_inverse_spec hp _ (values_sum w)).2] at h
  simpa only [basePairing,mul_comm] using h

omit [CharZero K] in
theorem base_add (v w z : Div p) :
    basePairing (values (K:=K) (v+w)) (values z) =
    basePairing (values v) (values z) + basePairing (values w) (values z) := by
  simp [basePairing,values,add_mul,Finset.sum_add_distrib]

/-- The full pinned integral relations map to zero already in the top pairing. -/
theorem relations_top_null (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (w : Div p) (hw : ∃ u t : Pinned p → ℤ, planeCoord w=(planeMatrix p).mulVecLin u + (p:ℤ) • t) :
    TopNull K w := by
  obtain ⟨n,B,hn,_,_,hBA,h⟩ := plane_integral_matrix hp ψ hψ
  obtain ⟨u,t,ht⟩ := hw
  intro v
  refine ⟨n,_,hn,h v w,?_⟩
  rw [ht,map_add,map_smul,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec,hBA,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,
    dotProduct_add,dotProduct_smul,dotProduct_smul]
  simp

end Heisenberg.AbelianPairing
