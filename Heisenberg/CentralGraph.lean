import Heisenberg.CentralRealization
import Heisenberg.BlockInvolution
import Heisenberg.IntegralSplitting

/-!
# The central row space of the graph

The row map of the residue pairing on integral central differences has
finite-dimensional image over the prime field. The involution on the
integral block represents the second argument without moving its scalars
to a splitting field.
-/

namespace Heisenberg.CentralRank

open Symbol CentralCharacter AbelianValuation AbelianPairing IntegralSplitting

noncomputable section

variable {p : ℕ} [Fact p.Prime] {t : ZMod p}
  {C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p}

set_option maxHeartbeats 1000000 in
theorem graph_realization (hp : 5 ≤ p)
    (hs : ∀ x y, C x y=C y x) (ha : ∀ x y z, C (x+y) z=C x z+C y z)
    (hrel : ∀ x r, W (χ p) 0 r → full (χ p) false x=r*relation (χ p) t 0 →
      ∀ y, C x y=0) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V)
      (_ : FiniteDimensional (ZMod p) V) (F : Form (ZMod p) V)
      (D : Realization (χ p) t F) (qrow : BlockOp p (Order p) → V),
      (∀ u v, F u v=F v u) ∧
      Function.Surjective (fun x => D.q (full (χ p) false x)) ∧
      (∀ x, qrow (full (χ p) true x)=D.q (full (χ p) false x)) ∧
      (∀ x y, F (D.q (full (χ p) false x)) (qrow (full (χ p) true y))=C x y) := by
  let L := Vertex p → ℤ
  let R : L →ₗ[ℤ] (L → ZMod p) :=
    (AddMonoidHom.mk' C (fun x y => funext (ha x y))).toIntLinearMap
  let π : L →ₗ[ℤ] ZMod p := 0
  let V := ↥(joint π R)
  let f : L →ₗ[ℤ] V := {
    toFun := imagePoint π R
    map_add' := fun x y => Subtype.ext ((π.prod R).map_add x y)
    map_smul' := fun n x => Subtype.ext ((π.prod R).map_smul n x) }
  have hf : Function.Surjective f := onto π R
  letI : Module.Finite ℤ V := Module.Finite.of_surjective f hf
  letI : FiniteDimensional (ZMod p) V := Module.Finite.of_restrictScalars_finite ℤ _ _
  obtain ⟨F,hF⟩ := descend π R hs
  have hfc (x y : L) : F (f x) (f y)=C x y := hF x y
  let g := fullLinear (χ p) false
  have hker (x : L) (hx : g x=0) : f x=0 := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact funext (hrel x 0 (Weight.zero _) (hx.trans (zero_mul _).symm))
  have hann (x : L) (r : BlockOp p (Order p)) (hr : W (χ p) 0 r)
      (hx : g x=r*relation (χ p) t 0) : F (f x)=0 := by
    apply LinearMap.ext
    intro w
    obtain ⟨y,rfl⟩ := hf w
    exact (hfc x y).trans (hrel x r hr hx y)
  obtain ⟨D,_,hq⟩ := realize hp (χ p) t F 0 g (full_weight _ false)
    (full_surjective p false) f hf hker hann (digits_order p) (divides_prime p)
  have hd (x : L) : D.q (full (χ p) false x)=f x := hq x
  let qrow (u : BlockOp p (Order p)) := D.q (adjoint p u)
  have hrow (x : L) : qrow (full (χ p) true x)=D.q (full (χ p) false x) := by
    unfold qrow
    rw [adjoint_full]
    rfl
  refine ⟨V,inferInstance,inferInstance,inferInstance,F,D,qrow,?_,?_,hrow,?_⟩
  · intro u v
    obtain ⟨x,rfl⟩ := hf u
    obtain ⟨y,rfl⟩ := hf v
    exact (hfc x y).trans ((hs x y).trans (hfc y x).symm)
  · intro u
    obtain ⟨x,rfl⟩ := hf u
    exact ⟨x,hd x⟩
  · intro x y
    rw [hrow,hd,hd,hfc]

end

end Heisenberg.CentralRank
