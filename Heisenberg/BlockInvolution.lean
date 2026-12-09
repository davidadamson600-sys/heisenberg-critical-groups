import Heisenberg.BlockSurjection

/-!
# The integral involution on the filtered block

The conjugate transpose is defined on the entire endomorphism ring. It sends
each group element to its inverse, so the reversed representation depends only
on the represented operator. Reversal preserves every filtration level.
-/

namespace Heisenberg.AbelianPairing

open Symbol CentralRank CentralCharacter AbelianValuation TreeProduct

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def reflect (p : ℕ) [Fact p.Prime] : Order p →+* Order p :=
  conjugate (-1:ZMod p) (neg_ne_zero.mpr one_ne_zero)

theorem reflect_χ (a : ZMod p) : reflect p (χ p a) = χ p (-a) := by
  rw [reflect,χ_conjugate,neg_one_mul]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
def adjoint (p : ℕ) [Fact p.Prime] : BlockOp p (Order p) →+ BlockOp p (Order p) where
  toFun u := Matrix.toLinAlgEquiv' (((reflect p).mapMatrix (LinearMap.toMatrixAlgEquiv' u)).transpose)
  map_zero' := by rw [map_zero,map_zero,Matrix.transpose_zero,map_zero]
  map_add' u v := by rw [map_add,map_add,Matrix.transpose_add,map_add]

theorem adjoint_mul (u v : BlockOp p (Order p)) :
    adjoint p (u*v) = adjoint p v * adjoint p u := by
  dsimp only [adjoint,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [map_mul,map_mul,Matrix.transpose_mul,map_mul]

theorem adjoint_scalar (a : Order p) :
    adjoint p (algebraMap (Order p) (BlockOp p (Order p)) a) =
      algebraMap (Order p) (BlockOp p (Order p)) (reflect p a) := by
  apply LinearMap.toMatrixAlgEquiv'.injective
  dsimp only [adjoint,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv',AlgEquiv.commutes,AlgEquiv.commutes]
  ext i j
  by_cases hij : i=j
  · subst j
    simp [RingHom.mapMatrix_apply,Matrix.algebraMap_matrix_apply]
  · simp [RingHom.mapMatrix_apply,Matrix.algebraMap_matrix_apply,hij,Ne.symm hij]

theorem adjoint_one (p : ℕ) [Fact p.Prime] : adjoint p 1 = 1 := by
  simpa only [map_one] using adjoint_scalar (1:Order p)

theorem adjoint_vertex (g : Vertex p) :
    adjoint p (vertexUnit (χ p) g) = ((↑(vertexUnit (χ p) g)⁻¹):BlockOp p (Order p)) := by
  apply LinearMap.toMatrixAlgEquiv'.injective
  dsimp only [adjoint,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
  ext i j
  rw [Matrix.transpose_apply]
  change reflect p (LinearMap.toMatrixAlgEquiv' (vertexUnit (χ p) g : BlockOp p (Order p)) j i) = _
  rw [LinearMap.toMatrixAlgEquiv'_apply,LinearMap.toMatrixAlgEquiv'_apply,
    vertex_action,vertex_star_action,map_mul,reflect_χ]
  by_cases h : j+g.1=i
  · subst i
    rw [add_sub_cancel_right,if_pos rfl,if_pos rfl,map_one]
  · have hn : i-g.1≠j := fun e => h ((sub_eq_iff_eq_add.mp e).symm)
    rw [if_neg h,if_neg hn,map_zero,mul_zero,mul_zero]

theorem adjoint_vertex_inverse (g : Vertex p) :
    adjoint p (↑(vertexUnit (χ p) g)⁻¹ : BlockOp p (Order p)) = vertexUnit (χ p) g := by
  rw [←vertex_inv,adjoint_vertex,vertex_inv,inv_inv]

theorem adjoint_full (x : Vertex p → ℤ) (s : Bool) :
    adjoint p (full (χ p) s x) = full (χ p) (!s) x := by
  rw [full,map_sum,full]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_zsmul]
  cases s
  · exact congrArg (x g • ·) (adjoint_vertex g)
  · exact congrArg (x g • ·) (adjoint_vertex_inverse g)

theorem full_star_zero (p : ℕ) [Fact p.Prime] (x : Vertex p → ℤ) :
    full (χ p) true x = 0 → full (χ p) false x = 0 := by
  intro h
  rw [←show (!true)=false from rfl,←adjoint_full,h,map_zero]

private theorem inv_weight {j : ℕ} {g : (BlockOp p (Order p))ˣ}
    (hg : g ∈ Subgroup.closure
      ({shiftUnit,phaseUnit (χ p),scalarUnit (χ p)} : Set (BlockOp p (Order p))ˣ))
    (h : W (χ p) j ((g:BlockOp p (Order p))-1)) :
    W (χ p) j ((↑g⁻¹:BlockOp p (Order p))-1) := by
  have hi : W (χ p) 0 (↑g⁻¹:BlockOp p (Order p)) := Weight.group (Subgroup.inv_mem _ hg)
  simpa [mul_sub] using Weight.neg (Weight.mul hi h)

set_option maxHeartbeats 900000 in
theorem adjoint_weight {j : ℕ} {u : BlockOp p (Order p)} (hu : W (χ p) j u) :
    W (χ p) j (adjoint p u) := by
  induction hu with
  | scalar hs =>
    obtain ⟨a,rfl⟩ := hs
    rw [adjoint_scalar]
    exact Weight.scalar ⟨_,rfl⟩
  | group hg =>
    obtain ⟨g,rfl⟩ := vertex_of_group _ hg
    rw [adjoint_vertex]
    exact Weight.group (Subgroup.inv_mem _ hg)
  | first =>
    have e := adjoint_vertex (p:=p) (1,0,0)
    rw [vertex_shift] at e
    rw [map_sub,e,adjoint_one]
    exact inv_weight (Subgroup.subset_closure (by simp)) Weight.first
  | second =>
    have e := adjoint_vertex (p:=p) (0,1,0)
    rw [vertex_phase] at e
    rw [map_sub,e,adjoint_one]
    exact inv_weight (Subgroup.subset_closure (by simp)) Weight.second
  | center =>
    have e := adjoint_vertex (p:=p) (0,0,1)
    rw [vertex_center] at e
    rw [map_sub,e,adjoint_one]
    exact inv_weight (Subgroup.subset_closure (by simp)) Weight.center
  | zero i => rw [map_zero]; exact Weight.zero _
  | add _ _ a b => rw [map_add]; exact Weight.add a b
  | neg _ a => rw [map_neg]; exact Weight.neg a
  | mul _ _ a b => rw [adjoint_mul,Nat.add_comm]; exact Weight.mul b a
  | down _ a => exact Weight.down a

theorem full_star_weight (p : ℕ) [Fact p.Prime] (x : Vertex p → ℤ) {j : ℕ}
    (hu : W (χ p) j (full (χ p) false x)) : W (χ p) j (full (χ p) true x) := by
  have e := adjoint_weight hu
  rw [adjoint_full] at e
  exact e

theorem adjoint_twice {j : ℕ} {u : BlockOp p (Order p)} (hu : W (χ p) j u) :
    adjoint p (adjoint p u) = u := by
  obtain ⟨x,rfl⟩ := full_surjective p false u (weight_zero_degree hu)
  rw [adjoint_full,adjoint_full,Bool.not_not]

theorem adjoint_onto {j : ℕ} {u : BlockOp p (Order p)} (hu : W (χ p) j u) :
    ∃ v, W (χ p) j v ∧ adjoint p v = u :=
  ⟨_,adjoint_weight hu,adjoint_twice hu⟩

end

end Heisenberg.AbelianPairing
