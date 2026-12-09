import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

namespace Heisenberg

abbrev Vertex (p : ℕ) := ZMod p × ZMod p × ZMod p

def origin (p : ℕ) : Vertex p := (0, 0, 0)

def stepA {p : ℕ} : Vertex p → Vertex p
  | (x, y, z) => (x + 1, y, z)

def stepB {p : ℕ} : Vertex p → Vertex p
  | (x, y, z) => (x, y + 1, z + x)

def stepC {p : ℕ} (t : ZMod p) : Vertex p → Vertex p
  | (x, y, z) => (x + 1, y + 1, z + x + t)

def Forward {p : ℕ} (t : ZMod p) (v w : Vertex p) : Prop :=
  w = stepA v ∨ w = stepB v ∨ w = stepC t v

instance {p : ℕ} (t : ZMod p) (v w : Vertex p) : Decidable (Forward t v w) :=
  inferInstanceAs (Decidable (_ = _ ∨ _ = _ ∨ _ = _))

private theorem forward_irrefl {p : ℕ} [Fact p.Prime] (t : ZMod p) (v : Vertex p) :
    ¬ Forward t v v := by
  obtain ⟨x,y,z⟩ := v
  simp [Forward, stepA, stepB, stepC]

def graph (p : ℕ) [Fact p.Prime] (t : ZMod p) : SimpleGraph (Vertex p) where
  Adj v w := Forward t v w ∨ Forward t w v
  symm _ _ := Or.symm
  loopless v := by simp [forward_irrefl]

instance (p : ℕ) [Fact p.Prime] (t : ZMod p) : DecidableRel (graph p t).Adj :=
  fun _ _ => inferInstanceAs (Decidable (Forward t _ _ ∨ Forward t _ _))

def laplacian (p : ℕ) [Fact p.Prime] (t : ZMod p) : Matrix (Vertex p) (Vertex p) ℤ :=
  fun v w => (if v = w then 6 else 0) - (if (graph p t).Adj v w then 1 else 0)

abbrev NonRoot (p : ℕ) := {v : Vertex p // v ≠ origin p}

def reducedLaplacian (p : ℕ) [Fact p.Prime] (t : ZMod p) :
    Matrix (NonRoot p) (NonRoot p) ℤ :=
  (laplacian p t).submatrix Subtype.val Subtype.val

abbrev CriticalGroup (p : ℕ) [Fact p.Prime] (t : ZMod p) :=
  (NonRoot p → ℤ) ⧸ LinearMap.range (reducedLaplacian p t).mulVecLin

def reflect {p : ℕ} : Vertex p → Vertex p
  | (x, y, z) => (y, x, x*y-z)

@[simp] theorem reflect_involution {p : ℕ} (v : Vertex p) : reflect (reflect v) = v := by
  obtain ⟨x,y,z⟩ := v
  simp [reflect, mul_comm]

@[simp] theorem reflect_origin (p : ℕ) : reflect (origin p) = origin p := by simp [reflect, origin]

@[simp] theorem reflect_stepA {p : ℕ} (v : Vertex p) : reflect (stepA v) = stepB (reflect v) := by
  obtain ⟨x,y,z⟩ := v
  simp [reflect, stepA, stepB]
  ring

@[simp] theorem reflect_stepB {p : ℕ} (v : Vertex p) : reflect (stepB v) = stepA (reflect v) := by
  obtain ⟨x,y,z⟩ := v
  simp [reflect, stepA, stepB]
  ring

@[simp] theorem reflect_stepC {p : ℕ} (t : ZMod p) (v : Vertex p) :
    reflect (stepC t v) = stepC (1-t) (reflect v) := by
  obtain ⟨x,y,z⟩ := v
  simp [reflect, stepC]
  ring

private theorem forward_reflect {p : ℕ} {t : ZMod p} {v w : Vertex p}
    (h : Forward t v w) : Forward (1-t) (reflect v) (reflect w) := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl (h ▸ reflect_stepA v))
  · exact Or.inl (h ▸ reflect_stepB v)
  · exact Or.inr (Or.inr (h ▸ reflect_stepC t v))

theorem forward_reflect_iff {p : ℕ} (t : ZMod p) (v w : Vertex p) :
    Forward (1-t) (reflect v) (reflect w) ↔ Forward t v w := by
  constructor
  · intro h
    simpa using forward_reflect h
  · exact forward_reflect

def graphTwistIso (p : ℕ) [Fact p.Prime] (t : ZMod p) : graph p t ≃g graph p (1-t) where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_involution
  right_inv := reflect_involution
  map_rel_iff' := by
    intro v w
    exact or_congr (forward_reflect_iff t v w) (forward_reflect_iff t w v)

end Heisenberg
