import Heisenberg.AbelianResidue
import Heisenberg.MiddleLayer

namespace Heisenberg.AbelianPairing

open Matrix GreenLayer

section Integer
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

def residueMatrix (p : ℕ) (M : Matrix ι ι ℤ) := M.map (Int.castRingHom (ZMod p))

omit [DecidableEq ι] in
theorem reduce_matrix (B : Matrix ι ι ℤ) (x : ι → ℤ) :
    reduce p (B.mulVecLin x) = (residueMatrix p B).mulVecLin (reduce p x) := by
  ext i
  simp [reduce,residueMatrix,mulVecLin_apply,mulVec,dotProduct]

omit [DecidableEq ι] in
theorem reduce_dot (x y : ι → ℤ) :
    ((x ⬝ᵥ y : ℤ):ZMod p)=reduce p x ⬝ᵥ reduce p y := by simp [dotProduct,reduce]

omit [DecidableEq ι] [Fintype ι] in
private theorem reduce_surjective (x : ι → ZMod p) : ∃ v, reduce p v=x := by
  choose v hv using fun i => ZMod.intCast_surjective (x i)
  exact ⟨v,funext hv⟩

omit [DecidableEq ι] [Fintype ι] in
theorem reduce_zero (x : ι → ℤ) : reduce p x=0 ↔ ∃ v, x=(p:ℤ) • v := by
  constructor
  · intro h
    have hd (i : ι) : (p:ℤ) ∣ x i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (congrFun h i)
    choose v hv using hd
    exact ⟨v,funext hv⟩
  · rintro ⟨v,rfl⟩
    ext i
    simp [reduce]

omit [DecidableEq ι] [Fintype ι] in
private theorem cancel_prime {x y : ι → ℤ} (h : (p:ℤ) • x = (p:ℤ) • y) : x=y :=
  funext fun i => mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.out.ne_zero) (congrFun h i)

private theorem scalar_action (A B : Matrix ι ι ℤ) (p : ℕ) (n : ℤ)
    (h : A*B=((p:ℤ)^2*n) • (1:Matrix ι ι ℤ)) (v : ι → ℤ) :
    A.mulVecLin (B.mulVecLin v)=(p:ℤ) • ((p:ℤ) • (n • v)) := by
  change A *ᵥ (B *ᵥ v) = _
  rw [mulVec_mulVec,h,smul_mulVec_assoc,one_mulVec,pow_two,MulAction.mul_smul,MulAction.mul_smul]

omit [DecidableEq ι] in
theorem matrix_range_lift (A : Matrix ι ι ℤ) (v : ι → ℤ) :
    reduce p v ∈ LinearMap.range (residueMatrix p A).mulVecLin ↔
      ∃ x y : ι → ℤ, v=A.mulVecLin x+(p:ℤ) • y := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨x,rfl⟩ := reduce_surjective w
    have he : reduce p (v-A.mulVecLin x)=0 := by rw [map_sub,reduce_matrix,hw,sub_self]
    obtain ⟨y,hy⟩ := (reduce_zero _).mp he
    exact ⟨x,y,by rw [←hy,add_sub_cancel]⟩
  · rintro ⟨x,y,rfl⟩
    refine ⟨reduce p x,?_⟩
    rw [map_add,reduce_matrix, (reduce_zero ((p:ℤ) • y)).mpr ⟨y,rfl⟩,add_zero]

/-- Integral replacement for the diagonalization step on the abelian quotient.
If B = n p² A⁻¹ with n prime to p, the radical on the first nullspace of
the divided pairing B/p is the image of A modulo p. -/
theorem integral_middle_radical (A B : Matrix ι ι ℤ) (n : ℤ) (hn : (n:ZMod p)≠0)
    (hs : B.transpose=B)
    (hAB : A*B=((p:ℤ)^2*n) • (1:Matrix ι ι ℤ))
    (hBA : B*A=((p:ℤ)^2*n) • (1:Matrix ι ι ℤ))
    (x y : ι → ℤ) (hx : B.mulVecLin x = (p:ℤ) • y) :
    (∀ v : ι → ℤ, reduce p (B.mulVecLin v)=0 → ((v ⬝ᵥ y : ℤ):ZMod p) = 0) ↔
      reduce p x ∈ LinearMap.range (residueMatrix p A).mulVecLin := by
  have ann : (∀ v : ι → ℤ, reduce p (B.mulVecLin v)=0 → ((v ⬝ᵥ y : ℤ):ZMod p) = 0) ↔
      reduce p y ∈ LinearMap.range (residueMatrix p B).mulVecLin := by
    have ort := IntegralLayers.orthogonal_lattice (p:=p) B hs (reduce p y)
    have he : reduce p y ∈ IntegralLayers.image p B ↔
        reduce p y ∈ LinearMap.range (residueMatrix p B).mulVecLin := by
      constructor
      · rintro ⟨u,hu⟩
        exact ⟨reduce p u,(reduce_matrix B u).symm.trans hu⟩
      · rintro ⟨v,hv⟩
        obtain ⟨u,rfl⟩ := reduce_surjective v
        exact ⟨u,(reduce_matrix B u).trans hv⟩
    rw [←he,←ort]
    constructor
    · intro h v
      rw [dotProduct_comm,←reduce_dot]
      exact h v.val v.property
    · intro h v hv
      rw [reduce_dot,dotProduct_comm]
      exact h ⟨v,hv⟩
  rw [ann]
  constructor
  · intro hy
    obtain ⟨u,w,hw⟩ := (matrix_range_lift B _).mp hy
    have eq : A.mulVecLin y = (p:ℤ) • (n • x) := by
      apply cancel_prime (p:=p)
      rw [←map_smul,←hx,scalar_action A B p n hAB]
    rw [hw,map_add,scalar_action A B p n hAB,map_smul,←smul_add] at eq
    have ey := cancel_prime (p:=p) eq
    have he : (residueMatrix p A).mulVecLin (reduce p w) = (n:ZMod p) • reduce p x := by
      have he' := congrArg (reduce p) ey
      rw [map_add,reduce_matrix,(reduce_zero ((p:ℤ) • (n • u))).mpr ⟨_,rfl⟩,zero_add] at he'
      exact he'.trans (by ext i; simp [reduce])
    refine ⟨(n:ZMod p)⁻¹ • reduce p w,?_⟩
    rw [map_smul,he,inv_smul_smul₀ hn]
  · intro h
    obtain ⟨u,w,rfl⟩ := (matrix_range_lift A _).mp h
    rw [map_add,scalar_action B A p n hBA,map_smul,←smul_add] at hx
    rw [matrix_range_lift]
    exact ⟨w,n • u,by rw [←cancel_prime (p:=p) hx,add_comm]⟩

end Integer

end Heisenberg.AbelianPairing
