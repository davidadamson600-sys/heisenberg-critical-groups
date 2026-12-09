import Heisenberg.Graph
import Heisenberg.Arithmetic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace Heisenberg

def backA {p : ℕ} : Vertex p → Vertex p
  | (x,y,z) => (x-1,y,z)

def backB {p : ℕ} : Vertex p → Vertex p
  | (x,y,z) => (x,y-1,z-x)

def backC {p : ℕ} (t : ZMod p) : Vertex p → Vertex p
  | (x,y,z) => (x-1,y-1,z-x+1-t)

def six {p : ℕ} (t : ZMod p) (v : Vertex p) : Fin 6 → Vertex p :=
  ![stepA v, stepB v, stepC t v, backA v, backB v, backC t v]

private theorem inverse_A {p : ℕ} (v : Vertex p) :
    backA (stepA v) = v ∧ stepA (backA v) = v := by
  obtain ⟨x,y,z⟩ := v
  simp [stepA, backA]

private theorem inverse_B {p : ℕ} (v : Vertex p) :
    backB (stepB v) = v ∧ stepB (backB v) = v := by
  obtain ⟨x,y,z⟩ := v
  simp [stepB, backB]

private theorem inverse_C {p : ℕ} (t : ZMod p) (v : Vertex p) :
    backC t (stepC t v) = v ∧ stepC t (backC t v) = v := by
  obtain ⟨x,y,z⟩ := v
  constructor <;> simp [stepC, backC] <;> ring

theorem adj_iff_six {p : ℕ} [Fact p.Prime] (t : ZMod p) (v w : Vertex p) :
    (graph p t).Adj v w ↔ ∃ i : Fin 6, six t v i = w := by
  constructor
  · rintro ((h|h|h)|(h|h|h))
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    · exact ⟨3,h ▸ (inverse_A w).1⟩
    · exact ⟨4,h ▸ (inverse_B w).1⟩
    · exact ⟨5,h ▸ (inverse_C t w).1⟩
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl (inverse_A v).2.symm)
    · exact Or.inr (Or.inr (Or.inl (inverse_B v).2.symm))
    · exact Or.inr (Or.inr (Or.inr (inverse_C t v).2.symm))

theorem six_injective {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) (v : Vertex p) :
    Function.Injective (six t v) := by
  obtain ⟨x,y,z⟩ := v
  have hpm (a : ZMod p) : a+1 ≠ a-1 := by
    intro h
    exact two_ne hp (by linear_combination h)
  have hself (a : ZMod p) : a ≠ a-1 := by
    intro h
    exact (one_ne_zero : (1:ZMod p) ≠ 0) (by linear_combination h)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [six, stepA, stepB, stepC, backA, backB, backC, hpm, hself, Ne.symm (hpm x), Ne.symm (hpm y)]

theorem degree_six {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) (v : Vertex p) :
    (graph p t).degree v = 6 := by
  classical
  have hn : (graph p t).neighborFinset v = Finset.univ.image (six t v) := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, adj_iff_six]
  change ((graph p t).neighborFinset v).card = 6
  rw [hn, Finset.card_image_of_injective _ (six_injective hp t v)]
  simp

end Heisenberg
