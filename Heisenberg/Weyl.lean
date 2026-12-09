import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel

namespace Heisenberg.Weyl

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- Words with every occurrence of Y moved to the cyclic vector, with at most
one surviving Y. The central letter carries degree two. -/
inductive Normal (x c : M →ₗ[k] M) (v yv : M) : ℕ → M → Prop
  | base : Normal x c v yv 0 v
  | first : Normal x c v yv 1 yv
  | leftX {i w} : Normal x c v yv i w → Normal x c v yv (i+1) (x w)
  | central {i w} : Normal x c v yv i w → Normal x c v yv (i+2) (c w)

def grade (x c : M →ₗ[k] M) (v yv : M) (i : ℕ) : Submodule k M :=
  Submodule.span k {w | Normal x c v yv i w}

private theorem lift_grade {x c : M →ₗ[k] M} {v yv : M} {i j : ℕ}
    (f : M →ₗ[k] M) (h : ∀ w, Normal x c v yv i w → f w ∈ grade x c v yv j)
    {w : M} (hw : w ∈ grade x c v yv i) : f w ∈ grade x c v yv j :=
  (show grade x c v yv i ≤ (grade x c v yv j).comap f from Submodule.span_le.mpr h) hw

private theorem x_grade {x c : M →ₗ[k] M} {v yv : M} {i : ℕ} {w : M}
    (hw : w ∈ grade x c v yv i) : x w ∈ grade x c v yv (i+1) :=
  lift_grade x (fun _ h => Submodule.subset_span (Normal.leftX h)) hw

private theorem c_grade {x c : M →ₗ[k] M} {v yv : M} {i : ℕ} {w : M}
    (hw : w ∈ grade x c v yv i) : c w ∈ grade x c v yv (i+2) :=
  lift_grade c (fun _ h => Submodule.subset_span (Normal.central h)) hw

/-- Full words in the two degree-one operators and the degree-two operator. -/
inductive Word (x y c : M →ₗ[k] M) (v : M) : ℕ → M → Prop
  | base : Word x y c v 0 v
  | leftX {i w} : Word x y c v i w → Word x y c v (i+1) (x w)
  | leftY {i w} : Word x y c v i w → Word x y c v (i+1) (y w)
  | central {i w} : Word x y c v i w → Word x y c v (i+2) (c w)

/-- Moving Y past X contributes one central letter. The sole quadratic relation
on the generating vector eliminates Y² there. -/
theorem normal_span {x y c : M →ₗ[k] M} {v : M}
    (hyx : ∀ w, y (x w) = x (y w) + c w)
    (hyc : Function.Commute (y : M → M) (c : M → M))
    (hq : y (y v) ∈ grade x c v (y v) 2) {i w} (h : Word x y c v i w) :
    w ∈ grade x c v (y v) i := by
  have hy {i : ℕ} {w : M} (hw : Normal x c v (y v) i w) :
      y w ∈ grade x c v (y v) (i+1) := by
    induction hw with
    | base => exact Submodule.subset_span Normal.first
    | first => exact hq
    | leftX h ih =>
      rw [hyx]
      exact Submodule.add_mem _ (x_grade ih) (Submodule.subset_span (Normal.central h))
    | central h ih =>
      rw [hyc]
      exact c_grade ih
  induction h with
  | base => exact Submodule.subset_span Normal.base
  | leftX _ ih => exact x_grade ih
  | leftY _ ih => exact lift_grade y (fun _ h => hy h) ih
  | central _ ih => exact c_grade ih

private def mon (x c : M →ₗ[k] M) (v yv : M) (a b : ℕ) (e : Bool) : M :=
  (x : M → M)^[a] ((c : M → M)^[b] (if e then yv else v))

private theorem monomial {x c : M →ₗ[k] M} {v yv : M}
    (hcx : Function.Commute (c : M → M) (x : M → M)) {i w}
    (h : Normal x c v yv i w) :
    ∃ a b : ℕ, ∃ e : Bool, i = a + 2*b + e.toNat ∧ w = mon x c v yv a b e := by
  induction h with
  | base => exact ⟨0,0,false,rfl,rfl⟩
  | first => exact ⟨0,0,true,rfl,rfl⟩
  | leftX _ ih =>
    obtain ⟨a,b,e,hi,hw⟩ := ih
    refine ⟨a+1,b,e,by omega,?_⟩
    rw [hw]
    simp only [mon, Function.iterate_succ_apply']
  | central _ ih =>
    obtain ⟨a,b,e,hi,hw⟩ := ih
    refine ⟨a,b+1,e,by omega,?_⟩
    rw [hw]
    simp only [mon, Function.iterate_succ_apply']
    exact hcx.iterate_right a _

/-- The homogeneous column span has dimension at most i+1. This proof uses a
spanning family, so it does not require a domain theorem for an Ore extension. -/
theorem grade_dim_le [Module.Finite k M] (x c : M →ₗ[k] M) (v yv : M)
    (hcx : Function.Commute (c : M → M) (x : M → M)) (i : ℕ) :
    Module.finrank k (grade x c v yv i) ≤ i+1 := by
  classical
  let f (j : Fin (i+1)) :=
    mon x c v yv j.val ((i-j.val)/2) (decide ((i-j.val)%2 = 1))
  have hs : grade x c v yv i ≤ Submodule.span k (Set.range f) := by
    apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨a,b,e,hi,rfl⟩ := monomial hcx hw
    apply Submodule.subset_span
    refine ⟨⟨a,by omega⟩,?_⟩
    change mon _ _ _ _ a ((i-a)/2) (decide ((i-a)%2 = 1)) = _
    cases e with
    | false =>
      simp at hi
      rw [show (i-a)/2=b by omega, show (i-a)%2=0 by omega]
      rfl
    | true =>
      simp at hi
      rw [show (i-a)/2=b by omega, show (i-a)%2=1 by omega]
      rfl
  letI := Fintype.ofFinite (Set.range f)
  have hh := finrank_span_le_card (R := k) (Set.range f)
  have hcard := Fintype.card_range_le f
  rw [Set.toFinset_card] at hh
  simpa using (Submodule.finrank_mono hs).trans (hh.trans hcard)

/-- The principal symbol x² + y² + (x+y)² eliminates the second Y. -/
theorem quadratic_normal {x y c : M →ₗ[k] M} {v : M} (h2 : (2:k) ≠ 0)
    (hyx : ∀ w, y (x w) = x (y w) + c w)
    (hq : x (x v) + y (y v) + (x+y) ((x+y) v) = 0) :
    y (y v) ∈ grade x c v (y v) 2 := by
  let G := grade x c v (y v) 2
  have hxx : x (x v) ∈ G := Submodule.subset_span (Normal.leftX (Normal.leftX Normal.base))
  have hxy : x (y v) ∈ G := Submodule.subset_span (Normal.leftX Normal.first)
  have hc : c v ∈ G := Submodule.subset_span (Normal.central Normal.base)
  have he : (2:k) • y (y v) = -((2:k) • x (x v) + (2:k) • x (y v) + c v) := by
    apply eq_neg_of_add_eq_zero_left
    simp only [LinearMap.add_apply, map_add, hyx] at hq
    simp only [two_smul]
    convert hq using 1 <;> abel
  have hmem : (2:k) • y (y v) ∈ G := by
    rw [he]
    exact G.neg_mem (G.add_mem (G.add_mem (G.smul_mem _ hxx) (G.smul_mem _ hxy)) hc)
  simpa [smul_smul, h2] using G.smul_mem (2:k)⁻¹ hmem

theorem word_dim_le [Module.Finite k M] (x y c : M →ₗ[k] M) (v : M)
    (h2 : (2:k) ≠ 0) (hcx : Function.Commute (c : M → M) (x : M → M))
    (hyc : Function.Commute (y : M → M) (c : M → M))
    (hyx : ∀ w, y (x w) = x (y w) + c w)
    (hq : x (x v) + y (y v) + (x+y) ((x+y) v) = 0) (i : ℕ) :
    Module.finrank k (Submodule.span k {w | Word x y c v i w}) ≤ i+1 := by
  have hs : Submodule.span k {w | Word x y c v i w} ≤ grade x c v (y v) i := by
    apply Submodule.span_le.mpr
    intro w hw
    exact normal_span hyx hyc (quadratic_normal h2 hyx hq) hw
  exact (Submodule.finrank_mono hs).trans (grade_dim_le x c v (y v) hcx i)

end Heisenberg.Weyl
