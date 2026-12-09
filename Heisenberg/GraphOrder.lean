import Heisenberg.Connectivity
import Heisenberg.Green
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

namespace Heisenberg

variable {p : ℕ} [Fact p.Prime]

/-- A function on the vertex lattice, harmonic away from the root, reaches its
maximum at the root. This uses only the six neighbors and graph connectivity. -/
theorem pinned_maximum (t : ZMod p) (y : Vertex p → ℤ)
    (harmonic : ∀ v, v ≠ origin p → lapValue t y v = 0) (v : Vertex p) :
    y v ≤ y (origin p) := by
  classical
  obtain ⟨m,_,h⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have hmax (w) : y w ≤ y m := h w (Finset.mem_univ w)
  by_contra! hpos
  have hm : y (origin p) < y m := hpos.trans_le (hmax v)
  have propagate {a b} (hab : (graph p t).Adj a b) (ha : y a = y m) : y b = y m := by
    have hn : a ≠ origin p := fun he => hm.ne (he ▸ ha)
    have hh := harmonic a hn
    have hs : (∑ i : Fin 6, (y m - y (six t a i))) = 0 := by
      rw [Finset.sum_sub_distrib]
      simpa [lapValue, ha, nsmul_eq_mul] using hh
    obtain ⟨i,rfl⟩ := (adj_iff_six t a b).mp hab
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hmax (six t a j)))).mp hs i (Finset.mem_univ i)
    exact (sub_eq_zero.mp hi).symm
  have transfer {a b} (w : (graph p t).Walk a b) : y a = y m → y b = y m := by
    induction w with
    | nil => exact id
    | cons hab _ ih => exact fun ha => ih (propagate hab ha)
  obtain ⟨w⟩ := connected p t m (origin p)
  exact hm.ne (transfer w rfl)

theorem reduced_injective (hp : 5 ≤ p) (t : ZMod p) :
    Function.Injective (reducedLaplacian p t).mulVecLin := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have nonpos (a : NonRoot p → ℤ) (ha : (reducedLaplacian p t).mulVecLin a = 0)
      (i : NonRoot p) : a i ≤ 0 := by
    let y := Lattice.zeroExtend (origin p) a
    have hn (v) (hv : v ≠ origin p) : lapValue t y v = 0 := by
      rw [← lapValue_eq hp]
      exact (Lattice.reduced_action (origin p) (laplacian p t) a ⟨v,hv⟩).trans (congrFun ha ⟨v,hv⟩)
    simpa [y] using pinned_maximum t y hn i.val
  funext i
  have h₁ := nonpos x hx i
  have h₂ := nonpos (-x) (by rw [map_neg,hx,neg_zero]) i
  change -x i ≤ 0 at h₂
  change x i = 0
  exact le_antisymm h₁ (by omega)

/-- The determinant here measures the index of the actual integer lattice. -/
theorem critical_order (hp : 5 ≤ p) (t : ZMod p) :
    Nat.card (CriticalGroup p t) = (reducedLaplacian p t).det.natAbs := by
  let f := (reducedLaplacian p t).mulVecLin
  let e := LinearEquiv.ofInjective f (reduced_injective hp t)
  have h := Submodule.natAbs_det_equiv (LinearMap.range f) e
  change (LinearMap.det f).natAbs = Nat.card (CriticalGroup p t) at h
  rw [← h]
  change (LinearMap.det (reducedLaplacian p t).mulVecLin).natAbs = _
  rw [← Matrix.toLin'_apply', LinearMap.det_toLin']

theorem critical_finite (hp : 5 ≤ p) (t : ZMod p) : Finite (CriticalGroup p t) := by
  let f := (reducedLaplacian p t).mulVecLin
  let e := LinearEquiv.ofInjective f (reduced_injective hp t)
  exact (LinearMap.range f).finiteQuotientOfFreeOfRankEq e.symm.finrank_eq

theorem reduced_det_ne_zero (hp : 5 ≤ p) (t : ZMod p) : (reducedLaplacian p t).det ≠ 0 := by
  letI := critical_finite hp t
  apply Int.natAbs_ne_zero.mp
  rw [← critical_order hp t]
  exact Nat.card_pos.ne'

end Heisenberg
