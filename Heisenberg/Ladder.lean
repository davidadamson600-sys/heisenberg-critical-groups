import Heisenberg.Filtration
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Prod

namespace Heisenberg

/-- A row or column label (weight, index shift) in the antidiagonal minor. -/
def LadderPositions (l : ℕ) := {z : ℤ × ℤ //
  -z.1 ≤ z.2 ∧ z.2 ≤ z.1 ∧ -(2*(l:ℤ)-z.1) ≤ z.2 ∧ z.2 ≤ 2*(l:ℤ)-z.1 ∧
    (z.1-z.2)%2 = 0}

/-- The two square coordinates are (weight+shift)/2 and (weight-shift)/2. -/
def ladderSquare (l : ℕ) : (Fin (l+1) × Fin (l+1)) ≃ LadderPositions l where
  toFun := fun ⟨a,b⟩ => ⟨((a.val:ℤ)+b.val, (a.val:ℤ)-b.val), by
    have ha := a.isLt
    have hb := b.isLt
    dsimp
    omega⟩
  invFun := fun ⟨⟨i,d⟩,h⟩ =>
    (⟨((i+d)/2).toNat, by dsimp at h; omega⟩,
     ⟨((i-d)/2).toNat, by dsimp at h; omega⟩)
  left_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨⟨i,d⟩,h⟩
    dsimp at h
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

theorem ladder_count (l : ℕ) : Nat.card (LadderPositions l) = (l+1)^2 := by
  rw [← Nat.card_congr (ladderSquare l)]
  simp [Nat.card_prod, pow_two]

/-- A matrix sorted by weights with diagonal equal-weight blocks and nonzero
diagonal entries has no kernel. No ordering of indices within a weight is needed. -/
theorem weighted_minor_injective {k ι : Type*} [Field k] [Fintype ι]
    (weight : ι → ℕ) (A : Matrix ι ι k)
    (hzero : ∀ i j, weight i ≤ weight j → i ≠ j → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0) : Function.Injective A.mulVecLin := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra hne
  let s := Finset.univ.filter (fun i => v i ≠ 0)
  have hs : s.Nonempty := by
    by_contra he
    apply hne
    funext j
    by_contra hj
    exact he ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image s weight hs
  have vi : v i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hsum : (∑ j, A i j * v j) = A i i * v i := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      by_cases hj : v j = 0
      · simp [hj]
      · rw [hzero i j (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)) hji.symm, zero_mul]
    · simp
  have hz : (∑ j, A i j * v j) = 0 := congrFun hv i
  exact mul_ne_zero (hdiag i) vi (hsum.symm.trans hz)

/-- An injective minor of a pairing bounds its ambient rank below. -/
theorem rank_from_minor {k V T ι : Type*} [Field k] [Fintype ι]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup T] [Module k T]
    (F : V →ₗ[k] T) (P : (ι → k) →ₗ[k] V) (Q : T →ₗ[k] (ι → k))
    (h : Function.Injective ((Q.comp F).comp P)) :
    Fintype.card ι ≤ Module.finrank k (LinearMap.range F) := by
  let g := F.rangeRestrict.comp P
  have hg : Function.Injective g := by
    intro x y hxy
    apply h
    exact congrArg Q (congrArg Subtype.val hxy)
  simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hg

end Heisenberg
