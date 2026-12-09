import Heisenberg.CentralRank

/-!
# Residue symbols after scalar extension

The integral words and the reduced pairing stay over their original rings.
Only their initial symbols and the coordinates of a rank factorization are
extended to the splitting field. In particular, no integral lift of a
splitting-field scalar is required.
-/

namespace Heisenberg.CentralRank

open Symbol LadderPairing

variable {p : ℕ} [Fact p.Prime] {O V : Type*} [CommRing O]
  [AddCommGroup V] [Module (ZMod p) V]
  {ψ : AddChar (ZMod p) O} {t : ZMod p} {F : Form (ZMod p) V}

/-- Boundary formulas over a splitting field, tested on integral words. -/
structure SplitBoundary (D : Realization ψ t F) (l : ℕ)
    (k : Type*) [Field k] [Algebra (ZMod p) k] where
  initial : ℕ → BlockOp p O → BlockOp p k
  unit_symbol : initial 0 1=1
  center : initial 2 ((scalarUnit ψ : BlockOp p O)-1)=1
  phase : initial 1 ((phaseUnit ψ : BlockOp p O)-1)=raise
  shift : initial 1 ((shiftUnit (p:=p) (O:=O) : BlockOp p O)-1)=lower (1:k)
  product : ∀ {i j u v}, W ψ i u → W ψ j v →
    initial (i+j) (u*v) = initial i u * initial j v
  qrow : BlockOp p O → V
  row_cover : ∀ {i u}, W ψ i u → ∃ v, W ψ i v ∧ qrow v=D.q u
  E : BlockOp p k
  T : BlockOp p k
  eig : hamiltonian * E = 0
  complement : hamiltonian * T = 1-E
  γ : k
  nonzero : γ≠0
  vanish : ∀ {i j u v}, W ψ i u → W ψ j v → 2*l < i+j → F (D.q u) (qrow v)=0
  trace : ∀ {i j u v}, W ψ i u → W ψ j v → i+j=2*l →
    algebraMap (ZMod p) k (F (D.q u) (qrow v)) =
      γ * Matrix.trace (LinearMap.toMatrix' (initial j v * initial i u * E))

variable {k : Type*} [Field k] [Algebra (ZMod p) k] {D : Realization ψ t F} {l : ℕ}

namespace SplitBoundary

/-- Matrix symbols attainable by taking splitting-field linear combinations of
integral words of the same declared weight. -/
def available (B : SplitBoundary D l k) (i : ℕ) : Submodule k (BlockOp p k) :=
  Submodule.span k {X | ∃ u, W ψ i u ∧ B.initial i u = X}

theorem includes (B : SplitBoundary D l k) {i u} (hu : W ψ i u) :
    B.initial i u ∈ B.available i :=
  Submodule.subset_span ⟨u,hu,rfl⟩

theorem one_mem (B : SplitBoundary D l k) : (1 : BlockOp p k) ∈ B.available 0 := by
  rw [←B.unit_symbol]
  exact B.includes (Weight.group (g:=1) (Subgroup.one_mem _))

theorem mul_mem (B : SplitBoundary D l k) {i j : ℕ} {X Y : BlockOp p k}
    (hx : X ∈ B.available i) (hy : Y ∈ B.available j) : X*Y ∈ B.available (i+j) := by
  unfold available at hx hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    rw [←B.product hu hv]
    exact B.includes (Weight.mul hu hv)
  | zero_left => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

theorem pow_mem (B : SplitBoundary D l k) {i : ℕ} {X : BlockOp p k}
    (hx : X ∈ B.available i) (n : ℕ) : X^n ∈ B.available (n*i) := by
  induction n with
  | zero => rw [pow_zero,Nat.zero_mul]; exact B.one_mem
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact B.mul_mem ih hx

private theorem linear_mem (B : SplitBoundary D l k) (a b : k) :
    a • raise + b • lower (1:k) ∈ B.available 1 := by
  have h₁ : (raise : BlockOp p k) ∈ B.available 1 := by
    rw [←B.phase]
    exact B.includes Weight.second
  have h₂ : lower (p:=p) (1:k) ∈ B.available 1 := by
    rw [←B.shift]
    exact B.includes Weight.first
  exact Submodule.add_mem _ (Submodule.smul_mem _ a h₁) (Submodule.smul_mem _ b h₂)

/-- Polarization uses only linear combinations in the span of initial symbols,
including when the prime field has no primitive cube root of unity. -/
theorem polar_word (B : SplitBoundary D l k) (hp : 5≤p) (ω κ : k)
    (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1)
    (i : ℕ) (d : ℤ) (hd : d.natAbs ≤ i) (hpar : ((i:ℤ)-d)%2=0) :
    let e := (stateBasis hp ω κ hω hnorm).equivFun
    ∃ X ∈ B.available i, e.conjRingEquiv X=act κ d := by
  let e := (stateBasis hp ω κ hω hnorm).equivFun
  obtain ⟨ep,eb⟩ := polar_coordinates hp ω κ hω hnorm
  have path : ∃ X ∈ B.available d.natAbs, e.conjRingEquiv X = act κ d := by
    by_cases h : 0≤d
    · have hx : polarP (p:=p) ω κ ∈ B.available 1 := B.linear_mem _ _
      have hm := B.pow_mem hx d.toNat
      rw [Nat.mul_one] at hm
      rw [show d.natAbs=d.toNat by omega]
      refine ⟨_,hm,?_⟩
      rw [map_pow,act,if_pos h]
      exact congrArg (fun f : BlockOp p k => f^d.toNat) ep
    · have hx : polarB (p:=p) ω κ ∈ B.available 1 := B.linear_mem _ _
      have hm := B.pow_mem hx (-d).toNat
      rw [Nat.mul_one] at hm
      rw [show d.natAbs=(-d).toNat by omega]
      refine ⟨_,hm,?_⟩
      rw [map_pow,act,if_neg h]
      exact congrArg (fun f : BlockOp p k => f^(-d).toNat) eb
  obtain ⟨X,hX,he⟩ := path
  have hc : (1 : BlockOp p k) ∈ B.available 2 := by
    rw [←B.center]
    exact B.includes Weight.center
  have hm := B.mul_mem (B.pow_mem hc ((i-d.natAbs)/2)) hX
  rw [one_pow,one_mul,show (i-d.natAbs)/2*2+d.natAbs=i by omega] at hm
  exact ⟨X,hm,he⟩

end SplitBoundary

/-- Coordinates of the image of a form give a dot-product factorization over
any extension field with exactly as many coordinates as the original rank. -/
theorem split_factorization [FiniteDimensional (ZMod p) V] (k : Type*) [Field k]
    [Algebra (ZMod p) k] (F : Form (ZMod p) V) :
    let n := Module.finrank (ZMod p) (LinearMap.range F)
    ∃ C R : V → Fin n → k, ∀ u v,
      C u ⬝ᵥ R v = algebraMap (ZMod p) k (F u v) := by
  let b := Module.finBasis (ZMod p) (LinearMap.range F)
  let f := algebraMap (ZMod p) k
  refine ⟨fun u i => f (b.repr (F.rangeRestrict u) i),fun v i => f ((b i).val v),?_⟩
  intro u v
  have h := congrArg (LinearMap.range F).subtype (b.sum_repr (F.rangeRestrict u))
  simp only [map_sum,map_smul,Submodule.subtype_apply] at h
  have e := congrArg (fun q : V →ₗ[ZMod p] ZMod p => q v) h
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at e
  simpa only [dotProduct,map_sum,map_mul] using congrArg f e

end Heisenberg.CentralRank
