import Heisenberg.IntegralLayers
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
The restricted second pairing on an integral lattice. We identify its radical
by orthogonality over the residue field and count its image using two exact
sequences. This avoids the diagonalization of a p-adic symmetric form.
-/

namespace Heisenberg.IntegralLayers

open GreenLayer Matrix

private theorem range_count {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →ₗ[ℤ] Y) (g : X →ₗ[ℤ] Z) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    Nat.card (LinearMap.range f) =
      Nat.card (LinearMap.range (f.comp (LinearMap.ker g).subtype)) *
      Nat.card (LinearMap.range g) := by
  let T : LinearMap.range f →ₗ[ℤ] Z :=
    ((LinearMap.ker f).liftQ g h).comp f.quotKerEquivRange.symm.toLinearMap
  have ht (x : X) (hx : f x ∈ LinearMap.range f) : T ⟨f x,hx⟩ = g x := by
    dsimp only [T, LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hg : LinearMap.range T = LinearMap.range g := by
    ext z
    constructor
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩
      exact ⟨x,(ht x _).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨f x,x,rfl⟩,ht x _⟩
  let j := (LinearMap.range f).subtype.comp (LinearMap.ker T).subtype
  have hj : Function.Injective j := fun _ _ e => Subtype.ext (Subtype.ext e)
  have he : LinearMap.range j = LinearMap.range (f.comp (LinearMap.ker g).subtype) := by
    ext y
    constructor
    · rintro ⟨⟨⟨_,x,rfl⟩,hx⟩,rfl⟩
      exact ⟨⟨x,(ht x _).symm.trans hx⟩,rfl⟩
    · rintro ⟨⟨x,hx⟩,rfl⟩
      exact ⟨⟨⟨f x,x,rfl⟩,(ht x _).trans hx⟩,rfl⟩
  have hc := T.toAddMonoidHom.ker.card_mul_index
  rw [AddSubgroup.index_ker] at hc
  change Nat.card (LinearMap.ker T) * Nat.card (LinearMap.range T) = _ at hc
  rw [Nat.card_congr (LinearEquiv.ofInjective j hj).toEquiv,he,hg] at hc
  exact hc.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [hp : Fact p.Prime]

/-- Preimage of the radical of the top residual pairing. -/
abbrev lattice (p : ℕ) (B : Matrix ι ι ℤ) :=
  LinearMap.ker ((reduce p).comp B.mulVecLin)

private theorem lattice_dvd (B : Matrix ι ι ℤ) (x : lattice p B) (i : ι) :
    (p:ℤ) ∣ B.mulVecLin x.val i :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (congrFun x.property i)

def divide (B : Matrix ι ι ℤ) (x : lattice p B) : ι → ℤ :=
  fun i => B.mulVecLin x.val i / (p:ℤ)

theorem divided_exact (B : Matrix ι ι ℤ) (x : lattice p B) :
    (p:ℤ) • divide B x = B.mulVecLin x.val :=
  funext fun i => Int.mul_ediv_cancel' (lattice_dvd B x i)

private theorem cancel_p {x y : ι → ℤ} (h : (p:ℤ) • x = (p:ℤ) • y) : x=y :=
  funext fun i => mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.out.ne_zero) (congrFun h i)

private def divideLin (p : ℕ) [Fact p.Prime] (B : Matrix ι ι ℤ) : lattice p B →ₗ[ℤ] (ι → ℤ) where
  toFun := divide B
  map_add' x y := by
    apply cancel_p (p:=p)
    rw [smul_add,divided_exact,divided_exact,divided_exact,Submodule.coe_add,map_add]
  map_smul' n x := by
    change divide B (n • x) = n • divide B x
    apply cancel_p (p:=p)
    rw [smul_comm (p:ℤ) n,divided_exact,divided_exact,Submodule.coe_smul_of_tower,map_smul]

/-- Bx/p reduced modulo p, defined only when each component is divisible. -/
def divided (p : ℕ) [Fact p.Prime] (B : Matrix ι ι ℤ) :
    lattice p B →ₗ[ℤ] (ι → ZMod p) := (reduce p).comp (divideLin p B)

private theorem second_image (B : Matrix ι ι ℤ) :
    Nat.card (image (p^2) B) =
      Nat.card (LinearMap.range (divided p B)) * Nat.card (image p B) := by
  let f := (reduce (p^2)).comp B.mulVecLin
  let g := (reduce p).comp B.mulVecLin
  have hk : LinearMap.ker f ≤ LinearMap.ker g := by
    intro x hx
    apply funext
    intro i
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (B.mulVecLin x i) (p^2)).mp (congrFun hx i)
    rw [Nat.cast_pow] at hd
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr ((dvd_pow_self _ (by decide : 2≠0)).trans hd)
  let s := f.comp (LinearMap.ker g).subtype
  have hker : LinearMap.ker s = LinearMap.ker (divided p B) := by
    ext x
    change reduce (p^2) (B.mulVecLin x.val) = 0 ↔ reduce p (divide B x) = 0
    rw [←divided_exact B x,funext_iff,funext_iff]
    apply forall_congr'
    intro i
    change (((p:ℤ)*divide B x i:ℤ):ZMod (p^2)) = 0 ↔ (divide B x i:ZMod p) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,pow_two]
    exact mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.out.ne_zero)
  let E := s.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (divided p B).quotKerEquivRange)
  exact (range_count f g hk).trans (congrArg (fun n => n * Nat.card (image p B))
    (Nat.card_congr E.toEquiv))

/-- Exact orthogonal complement over the residue field. -/
private theorem image_orthogonal {k : Type*} [Field k] (M : Matrix ι ι k)
    (hs : M.transpose=M) (z : ι → k) :
    (∀ y : ι → k, M.mulVecLin y = 0 → dotProduct z y = 0) ↔
      z ∈ LinearMap.range M.mulVecLin := by
  constructor
  · intro h
    let φ : (ι → k) →ₗ[k] k :=
      { toFun := dotProduct z
        map_add' := fun _ _ => dotProduct_add _ _ _
        map_smul' := fun a x => dotProduct_smul a z x }
    have hm : φ ∈ LinearMap.range M.mulVecLin.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      exact (Submodule.mem_dualAnnihilator _).mpr h
    obtain ⟨ψ,hψ⟩ := hm
    let v : ι → k := fun i => ψ (Pi.single i 1)
    have hv (x : ι → k) : dotProduct v x = ψ x := by
      have hex : ∑ i, x i • (Pi.single i (1:k) : ι → k) = x := by
        ext j
        simp [Finset.sum_apply,Pi.single_apply]
      calc
        dotProduct v x = ψ (∑ i, x i • (Pi.single i (1:k) : ι → k)) := by
          simp [dotProduct,v,map_sum,mul_comm]
        _ = ψ x := congrArg ψ hex
    refine ⟨v,?_⟩
    have H (x : ι → k) : dotProduct (M.mulVecLin v) x = dotProduct z x := by
      change dotProduct (M *ᵥ v) x = _
      rw [←Matrix.vecMul_transpose,hs,←Matrix.dotProduct_mulVec,hv]
      exact DFunLike.congr_fun hψ x
    exact funext fun i => by simpa using H (Pi.single i 1)
  · rintro ⟨v,rfl⟩ y hy
    change dotProduct (M *ᵥ v) y = 0
    change M *ᵥ y = 0 at hy
    rw [←Matrix.vecMul_transpose,hs,←Matrix.dotProduct_mulVec,hy,dotProduct_zero]

private theorem reduce_action (p : ℕ) (B : Matrix ι ι ℤ) (x : ι → ℤ) :
    reduce p (B.mulVecLin x) = (B.map (Int.castRingHom (ZMod p))).mulVecLin (reduce p x) := by
  ext i
  simp [reduce,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]

private theorem reduce_surjective (p : ℕ) :
    Function.Surjective (reduce (ι:=ι) p) := by
  intro x
  choose y hy using fun i => ZMod.intCast_surjective (x i)
  exact ⟨y,funext hy⟩

/-- The image of the integral matrix modulo p is the entire annihilator
of its residual kernel, with both arguments represented by integral lifts. -/
theorem orthogonal_lattice (B : Matrix ι ι ℤ) (hs : B.transpose=B) (v : ι → ZMod p) :
    (∀ y : lattice p B, dotProduct v (reduce p y.val) = 0) ↔ v ∈ image p B := by
  let M := B.map (Int.castRingHom (ZMod p))
  have ht : M.transpose = M := by
    ext i j
    exact congrArg (Int.castRingHom (ZMod p)) (congrFun (congrFun hs i) j)
  constructor
  · intro h
    have hM (y : ι → ZMod p) (hy : M.mulVecLin y = 0) : dotProduct v y = 0 := by
      obtain ⟨u,rfl⟩ := reduce_surjective p y
      exact h ⟨u,(reduce_action p B u).trans hy⟩
    obtain ⟨w,hw⟩ := (image_orthogonal M ht v).mp hM
    obtain ⟨x,rfl⟩ := reduce_surjective p w
    exact ⟨x,(reduce_action p B x).trans hw⟩
  · rintro ⟨x,hx⟩ y
    have hm : v ∈ LinearMap.range M.mulVecLin :=
      ⟨reduce p x,(reduce_action p B x).symm.trans hx⟩
    exact (image_orthogonal M ht v).mpr hm _ ((reduce_action p B y.val).symm.trans y.property)

/-- The second residual pairing x,y ↦ (Bx/p)⋅y mod p on the exact integral
preimage of the top radical. A row is represented by its function on all y. -/
def pairing (p : ℕ) [Fact p.Prime] (B : Matrix ι ι ℤ) :
    lattice p B →ₗ[ℤ] (lattice p B → ZMod p) where
  toFun x y := dotProduct (divided p B x) (reduce p y.val)
  map_add' x y := by
    funext w
    rw [map_add,add_dotProduct]
    rfl
  map_smul' n x := by
    funext w
    rw [map_smul,smul_dotProduct]
    rfl

theorem pairing_radical (B : Matrix ι ι ℤ) (hs : B.transpose = B) (x : lattice p B) :
    pairing p B x = 0 ↔ divided p B x ∈ image p B := by
  rw [funext_iff]
  exact orthogonal_lattice B hs _

private theorem second_radical_image (B : Matrix ι ι ℤ) (hs : B.transpose=B) :
    LinearMap.range ((divided p B).comp (LinearMap.ker (pairing p B)).subtype) = image p B := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact (pairing_radical B hs x.val).mp x.property
  · rintro ⟨x,hx⟩
    have hx₀ : (p:ℤ) • x ∈ lattice p B := by
      change reduce p (B.mulVecLin ((p:ℤ) • x)) = 0
      rw [map_smul,map_smul]
      ext i
      simp [zsmul_eq_mul]
    let y : lattice p B := ⟨(p:ℤ) • x,hx₀⟩
    have hy : divide B y = B.mulVecLin x := by
      apply cancel_p (p:=p)
      rw [divided_exact,←map_smul]
    have hv : divided p B y = v := by
      change reduce p (divide B y) = v
      rw [hy]
      exact hx
    exact ⟨⟨y,(pairing_radical B hs y).mpr (hv.symm ▸ (show v ∈ image p B from ⟨x,hx⟩))⟩,hv⟩

/-- The ratio |im(B mod p²)| / |im(B mod p)|² equals the number of distinct
rows of the restricted pairing. No diagonal basis over a p-adic field enters. -/
theorem second_pairing_count (p : ℕ) [Fact p.Prime] (B : Matrix ι ι ℤ) (hs : B.transpose=B) :
    Nat.card (image (p^2) B) =
    Nat.card (LinearMap.range (pairing p B)) * (Nat.card (image p B))^2 := by
  have h : LinearMap.ker (divided p B) ≤ LinearMap.ker (pairing p B) := by
    intro x hx
    apply (pairing_radical B hs x).mpr
    rw [show divided p B x = 0 from hx]
    exact (image p B).zero_mem
  rw [second_image,range_count (divided p B) (pairing p B) h,second_radical_image B hs]
  ring

/-- From the two integral residual pairings and the order to the full additive
classification. The cofactor may be any integer prime to p. -/
theorem classify_by_pairings (A B : Matrix ι ι ℤ) [Finite (MatrixCoker A)] {d : ℕ}
    (hd : ¬p ∣ d) (hinj : Function.Injective A.mulVecLin)
    (hAB : A*B = (p^3*d) • 1) (hs : B.transpose=B) (a b c : ℕ)
    (htop : Nat.card (image p B) = p^c)
    (hmiddle : Nat.card (LinearMap.range (pairing p B)) = p^b)
    (hsize : Nat.card (pPrimary p (MatrixCoker A)) = p^(a+2*b+3*c)) :
    Nonempty (pPrimary p (MatrixCoker A) ≃+ Layers p a b c) := by
  refine classify A B hd hinj hAB a b c htop ?_ hsize
  rw [second_pairing_count p B hs,htop,hmiddle,←pow_mul,←pow_add,Nat.mul_comm c 2]

end Heisenberg.IntegralLayers
