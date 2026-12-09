import Heisenberg.BlockWeights
import Heisenberg.CentralCharacter

/-!
# The integral block image

The horizontal generators generate the finite Schrödinger group together
with the central scalar. Its integral span already contains the images of
all coefficients in the cyclotomic order. Both conventions therefore attain
every weight-zero word, with no enlargement of the input lattice.
-/

namespace Heisenberg.AbelianPairing

open Symbol CentralRank CentralCharacter AbelianValuation

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {O : Type*} [CommRing O]

def prodV (g r : Vertex p) : Vertex p :=
  (g.1+r.1,g.2.1+r.2.1,g.2.2+r.2.2+g.1*r.2.1)

def invV (g : Vertex p) : Vertex p := (-g.1,-g.2.1,g.1*g.2.1-g.2.2)

theorem vertex_mul (ψ : AddChar (ZMod p) O) (g r : Vertex p) :
    vertexUnit ψ (prodV g r) = vertexUnit ψ g * vertexUnit ψ r := by
  apply Units.ext
  apply LinearMap.ext
  intro f
  funext i
  rw [Units.val_mul,Module.End.mul_apply,vertex_action,vertex_action,vertex_action]
  dsimp only [prodV]
  rw [show g.2.2+r.2.2+g.1*r.2.1+i*(g.2.1+r.2.1) =
      (g.2.2+i*g.2.1)+(r.2.2+(i+g.1)*r.2.1) by ring,ψ.map_add_eq_mul,mul_assoc,add_assoc]

theorem vertex_inv (ψ : AddChar (ZMod p) O) (g : Vertex p) :
    vertexUnit ψ (invV g) = (vertexUnit ψ g)⁻¹ := by
  apply Units.ext
  apply LinearMap.ext
  intro f
  funext i
  rw [vertex_action,vertex_star_action]
  dsimp only [invV]
  rw [show g.1*g.2.1-g.2.2+i*(-g.2.1) = -(g.2.2+(i-g.1)*g.2.1) by ring,sub_eq_add_neg i]

theorem vertex_origin (ψ : AddChar (ZMod p) O) : vertexUnit ψ (origin p) = 1 := by
  simp [vertexUnit,origin]

theorem vertex_shift (ψ : AddChar (ZMod p) O) : vertexUnit ψ (1,0,0) = shiftUnit := by
  simp [vertexUnit,ZMod.val_one'' hp.out.ne_one]

theorem vertex_phase (ψ : AddChar (ZMod p) O) : vertexUnit ψ (0,1,0) = phaseUnit ψ := by
  simp [vertexUnit,ZMod.val_one'' hp.out.ne_one]

theorem vertex_center (ψ : AddChar (ZMod p) O) : vertexUnit ψ (0,0,1) = scalarUnit ψ := by
  simp [vertexUnit,ZMod.val_one'' hp.out.ne_one]

theorem vertex_of_group (ψ : AddChar (ZMod p) O) {g : (BlockOp p O)ˣ}
    (hg : g ∈ Subgroup.closure ({shiftUnit,phaseUnit ψ,scalarUnit ψ} : Set (BlockOp p O)ˣ)) :
    ∃ v, vertexUnit ψ v = g := by
  induction hg using Subgroup.closure_induction with
  | mem v hv =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨_,vertex_shift ψ⟩
    · exact ⟨_,vertex_phase ψ⟩
    · exact ⟨_,vertex_center ψ⟩
  | one => exact ⟨_,vertex_origin ψ⟩
  | mul v w _ _ a b =>
    obtain ⟨x,rfl⟩ := a
    obtain ⟨y,rfl⟩ := b
    exact ⟨_,vertex_mul ψ x y⟩
  | inv v _ a =>
    obtain ⟨x,rfl⟩ := a
    exact ⟨_,vertex_inv ψ x⟩

def fullLinear (ψ : AddChar (ZMod p) O) (s : Bool) : (Vertex p → ℤ) →ₗ[ℤ] BlockOp p O where
  toFun := full ψ s
  map_add' := full_add ψ s
  map_smul' := full_smul ψ s

def image (ψ : AddChar (ZMod p) O) (s : Bool) := LinearMap.range (fullLinear ψ s)

theorem vertex_mem (ψ : AddChar (ZMod p) O) (s : Bool) (g : Vertex p) :
    (vertexUnit ψ g:BlockOp p O) ∈ image ψ s := by
  cases s
  · exact ⟨Pi.single g 1,full_single ψ false g⟩
  · refine ⟨Pi.single (invV g) 1,?_⟩
    change full ψ true _ = _
    rw [full_single,if_pos rfl,vertex_inv,inv_inv]

theorem image_one (ψ : AddChar (ZMod p) O) (s : Bool) : (1:BlockOp p O) ∈ image ψ s := by
  simpa only [vertex_origin,Units.val_one] using vertex_mem ψ s (origin p)

theorem image_mul (ψ : AddChar (ZMod p) O) (s : Bool)
    {a b : BlockOp p O} (ha : a ∈ image ψ s) (hb : b ∈ image ψ s) :
    a*b ∈ image ψ s := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  change full ψ s x * full ψ s y ∈ _
  rw [full,full,Finset.sum_mul]
  refine (image ψ s).sum_mem fun g _ => ?_
  rw [Finset.mul_sum]
  refine (image ψ s).sum_mem fun r _ => ?_
  rw [smul_mul_assoc,mul_smul_comm]
  apply (image ψ s).smul_mem
  apply (image ψ s).smul_mem
  cases s
  · simpa only [Bool.false_eq_true,if_false,vertex_mul,Units.val_mul] using
      vertex_mem ψ false (prodV g r)
  · simpa only [if_true,vertex_mul,vertex_inv,Units.val_mul] using
      vertex_mem ψ true (prodV (invV g) (invV r))

open Polynomial in
theorem image_scalar (p : ℕ) [Fact p.Prime] (s : Bool) (a : Order p) :
    algebraMap (Order p) (BlockOp p (Order p)) a ∈ image (χ p) s := by
  let f := (algebraMap (Order p) (BlockOp p (Order p))).comp (Ideal.Quotient.mk (geomIdeal p))
  have hX : f X ∈ image (χ p) s := by
    have e := vertex_mem (χ p) s (0,0,1)
    rw [vertex_center,scalarUnit] at e
    change algebraMap (Order p) (BlockOp p (Order p)) (χ p 1) ∈ image (χ p) s at e
    rw [χ_one] at e
    exact e
  obtain ⟨q,rfl⟩ := (Ideal.Quotient.mk_surjective (I:=geomIdeal p)) a
  change f q ∈ image (χ p) s
  induction q using Polynomial.induction_on with
  | C z =>
    have he : f (C z) = z • (1:BlockOp p (Order p)) := by
      rw [show C z=(z:ℤ[X]) by simp,map_intCast,zsmul_eq_mul,mul_one]
    rw [he]
    exact (image _ _).smul_mem z (image_one _ _)
  | add q r hq hr => rw [map_add]; exact (image _ _).add_mem hq hr
  | monomial n z ih =>
    rw [pow_succ,←mul_assoc,map_mul]
    exact image_mul _ _ ih hX

set_option maxHeartbeats 1200000 in
theorem full_surjective (p : ℕ) [Fact p.Prime] (s : Bool) (u : BlockOp p (Order p))
    (hu : W (χ p) 0 u) : ∃ x : Vertex p → ℤ, full (χ p) s x = u := by
  suffices ∀ {i v}, W (χ p) i v → v ∈ image (χ p) s from this hu
  intro i v h
  induction h with
  | scalar hc =>
    obtain ⟨a,rfl⟩ := hc
    exact image_scalar p s a
  | group hg =>
    obtain ⟨g,rfl⟩ := vertex_of_group _ hg
    exact vertex_mem (χ p) s g
  | first =>
    exact (image (χ p) s).sub_mem (by simpa only [vertex_shift] using vertex_mem (χ p) s (1,0,0))
      (image_one (χ p) s)
  | second =>
    exact (image (χ p) s).sub_mem (by simpa only [vertex_phase] using vertex_mem (χ p) s (0,1,0))
      (image_one (χ p) s)
  | center =>
    exact (image (χ p) s).sub_mem (by simpa only [vertex_center] using vertex_mem (χ p) s (0,0,1))
      (image_one (χ p) s)
  | zero _ => exact (image (χ p) s).zero_mem
  | add _ _ a b => exact (image (χ p) s).add_mem a b
  | neg _ a => exact (image (χ p) s).neg_mem a
  | mul _ _ a b => exact image_mul (χ p) s a b
  | down _ a => exact a

end

end Heisenberg.AbelianPairing
