import Heisenberg.Graph
import Mathlib.GroupTheory.OrderOfElement

namespace Heisenberg

def pPrimary (p : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {x | ∃ n : ℕ, p^n • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n, ?_⟩
    have hx : p^(m+n) • x = 0 := by rw [pow_add, mul_comm, mul_smul, hm, smul_zero]
    have hy : p^(m+n) • y = 0 := by rw [pow_add, mul_smul, hn, smul_zero]
    rw [nsmul_add, hx, hy, add_zero]
  neg_mem' := by
    rintro x ⟨n,hn⟩
    exact ⟨n, by simp [hn]⟩

theorem mem_primary_iff_order {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] (x : G) :
    x ∈ pPrimary p G ↔ ∃ n : ℕ, addOrderOf x = p^n :=
  exists_addOrderOf_eq_prime_pow_iff.symm

abbrev Primary (p : ℕ) [Fact p.Prime] (t : ZMod p) := ↥(pPrimary p (CriticalGroup p t))

end Heisenberg
