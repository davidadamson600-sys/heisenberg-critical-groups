import Heisenberg.Neighbors
import Mathlib.Combinatorics.SimpleGraph.Path

namespace Heisenberg

variable {p : ℕ} [Fact p.Prime] (t : ZMod p)

private theorem step_reachable (v : Vertex p) (i : Fin 6) :
    (graph p t).Reachable v (six t v i) :=
  ((adj_iff_six t v _).mpr ⟨i,rfl⟩).reachable

/-- The four moves A, B, A⁻¹, B⁻¹ add one central unit. -/
theorem central_step (x y z : ZMod p) :
    (graph p t).Reachable (x,y,z) (x,y,z+1) := by
  let v : Vertex p := (x,y,z)
  have h₁ := step_reachable t v 0
  have h₂ := step_reachable t (stepA v) 1
  have h₃ := step_reachable t (stepB (stepA v)) 3
  have h₄ := step_reachable t (backA (stepB (stepA v))) 4
  have h : (graph p t).Reachable v (backB (backA (stepB (stepA v)))) :=
    ((h₁.trans h₂).trans h₃).trans h₄
  convert h using 1
  dsimp [v, backB, backA, stepB, stepA]
  congr 1 <;> simp <;> ring

theorem connected (p : ℕ) [Fact p.Prime] (t : ZMod p) : (graph p t).Connected := by
  apply ((graph p t).connected_iff_exists_forall_reachable).mpr
  refine ⟨origin p, ?_⟩
  rintro ⟨x,y,z⟩
  have hy (n : ℕ) : (graph p t).Reachable (origin p) (0,(n:ZMod p),0) := by
    induction n with
    | zero => simpa [origin] using (SimpleGraph.Reachable.refl (G := graph p t) (origin p))
    | succ n ih =>
      have h : (graph p t).Reachable (0,(n:ZMod p),0) (stepB (0,(n:ZMod p),0)) :=
        step_reachable t _ 1
      simpa [stepB] using ih.trans h
  have hx (n : ℕ) : (graph p t).Reachable (0,y,0) ((n:ZMod p),y,0) := by
    induction n with
    | zero => simpa using (SimpleGraph.Reachable.refl (G := graph p t) (0,y,0))
    | succ n ih =>
      have h : (graph p t).Reachable ((n:ZMod p),y,0) (stepA ((n:ZMod p),y,0)) :=
        step_reachable t _ 0
      simpa [stepA] using ih.trans h
  have hz (n : ℕ) : (graph p t).Reachable (x,y,0) (x,y,(n:ZMod p)) := by
    induction n with
    | zero => simpa using (SimpleGraph.Reachable.refl (G := graph p t) (x,y,0))
    | succ n ih => simpa using ih.trans (central_step t x y n)
  have h₁ : (graph p t).Reachable (origin p) (0,y,0) := by simpa using hy y.val
  have h₂ : (graph p t).Reachable (0,y,0) (x,y,0) := by simpa using hx x.val
  have h₃ : (graph p t).Reachable (x,y,0) (x,y,z) := by simpa using hz z.val
  exact (h₁.trans h₂).trans h₃

end Heisenberg
