import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Heisenberg.RankExtension

noncomputable section
variable {k K ι κ : Type*} [Field k] [Field K] [Algebra k K]

/-- Coefficientwise extension on a finite coordinate space. -/
def extend (K : Type*) [Field K] [Algebra k K] (x : ι → k) : ι → K :=
  fun i => algebraMap k K (x i)

/-- Independence after scalar extension follows by extracting each coordinate
of a relation in an arbitrary k-basis of the larger field. -/
theorem independent {n : ℕ} {b : Fin n → ι → k} (hb : LinearIndependent k b) :
    LinearIndependent K (fun j => extend K (b j)) := by
  classical
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c hc i
  let e := Module.Free.chooseBasis k K
  apply e.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro j
  change e.coord j (c i) = 0
  apply hb (fun a => e.coord j (c a))
  funext t
  have h : (∑ a, c a * algebraMap k K (b a t)) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,extend,Pi.zero_apply] using
      congrFun hc t
  have hm (a : Fin n) : c a * algebraMap k K (b a t) = b a t • c a := by
    rw [Algebra.smul_def,mul_comm]
  simp_rw [hm] at h
  have h' := congrArg (e.coord j) h
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero,Finset.sum_apply,Pi.smul_apply,
    Pi.zero_apply,mul_comm] using h'

/-- Ranks of maps given by the same coordinate formulas are unchanged by
extension of the ground field. No lift of a vector-space decomposition is assumed. -/
theorem rank_eq [Fintype ι] [Fintype κ]
    (f : (ι → k) →ₗ[k] (κ → k)) (g : (ι → K) →ₗ[K] (κ → K))
    (h : ∀ x, g (extend K x)=extend K (f x)) :
    Module.finrank K (LinearMap.range g) = Module.finrank k (LinearMap.range f) := by
  classical
  let n := Module.finrank k (LinearMap.range f)
  let b := Module.finBasis k (LinearMap.range f)
  let v : Fin n → κ → k := fun i => (b i).val
  let w : Fin n → κ → K := fun i => extend K (v i)
  have hi : LinearIndependent k v :=
    b.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
  have hi' : LinearIndependent K w := independent hi
  let S := Submodule.span K (Set.range w)
  have hc (x : ι → k) : extend K (f x) ∈ S := by
    let y : LinearMap.range f := ⟨f x, x, rfl⟩
    have hy : (∑ i, (b.repr y i) • (v i))=f x := by
      simpa only [map_sum,map_smul,v,Submodule.subtype_apply,y] using
        congrArg (LinearMap.range f).subtype (b.sum_repr y)
    rw [←hy]
    have he : extend K (∑ i, (b.repr y i) • (v i)) =
        ∑ i, (algebraMap k K (b.repr y i)) • w i := by
      funext j
      simp only [extend,Finset.sum_apply,w,Pi.smul_apply,smul_eq_mul,map_sum,map_mul]
    rw [he]
    exact S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have he : LinearMap.range g=S := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      have hex : x = ∑ i, x i • extend K (Pi.single i (1:k)) := by
        funext j
        simp [Finset.sum_apply,extend,Pi.single_apply]
      rw [hex,map_sum]
      apply S.sum_mem
      intro i _
      rw [map_smul,h]
      exact S.smul_mem _ (hc _)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨x,hx⟩ := (b i).property
      exact ⟨extend K x,by rw [h,hx]⟩
  rw [he]
  simpa only [Fintype.card_fin] using finrank_span_eq_card hi'

end
end Heisenberg.RankExtension
