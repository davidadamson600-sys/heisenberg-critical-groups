import Heisenberg.InvariantFactors
import Heisenberg.NineteenLayer
import Heisenberg.GraphOrder
import Heisenberg.Kirchhoff
import Heisenberg.PrimaryOrder
import Mathlib.GroupTheory.Index

namespace Heisenberg

/-- Counting the image of the square scalar reads off exactly the number of
cyclic summands of order p³ in any three-layer decomposition. -/
theorem last_card_of_layers {p : ℕ} [hp : Fact p.Prime] {G : Type*} [AddCommGroup G]
    {a b c : ℕ} (E : G ≃+ Layers p a b c) :
    Nat.card (LinearMap.range ((p^2 : ℕ) • (LinearMap.id : G →ₗ[ℤ] G))) = p^c := by
  let F := ((p^2 : ℕ) • (LinearMap.id : G →ₗ[ℤ] G)).toAddMonoidHom
  have H := F.ker.card_mul_index
  rw [AddSubgroup.index_ker] at H
  change Nat.card (Killed (p^2) G) * Nat.card (LinearMap.range
    ((p^2 : ℕ) • (LinearMap.id : G →ₗ[ℤ] G))) = Nat.card G at H
  have hk : Nat.card (Killed (p^2) G) = p^(a + 2*b + 2*c) := by
    rw [Nat.card_congr (killedCongr (p^2) E), killed_layers_card]
    simp
  have hg : Nat.card G = p^(a+2*b+3*c) := by
    rw [Nat.card_congr E.toEquiv, Nat.card_eq_fintype_card]
    simp [Layers,Fintype.card_fun,pow_add,pow_mul,mul_assoc]
  rw [hk,hg,show a+2*b+3*c=(a+2*b+2*c)+c by omega, pow_add p (a+2*b+2*c) c] at H
  exact Nat.mul_left_cancel (pow_pos hp.out.pos _) H

/-- At either of the exceptional twists over 19, the actual primary group
has some numbers of lower factors and exactly ten factors of order 19³. -/
theorem Nineteen.exceptional_top_multiplicity (t : ZMod 19) (h : Exceptional t) :
    ∃ a b : ℕ, Nonempty (Primary 19 t ≃+ Layers 19 a b 10) := by
  letI := critical_finite (by decide : 5 ≤ 19) t
  have hann : ∀ x : Primary 19 t, (19^3 : ℕ) • x = 0 :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp
      (dvd_of_eq (Nineteen.exceptional_exponent t h))
  obtain ⟨a,b,c,⟨E⟩⟩ := three_layers_of_annihilator (Primary 19 t) hann
  have hc := (last_card_of_layers E).symm.trans (Nineteen.exceptional_last_card t h)
  have hc' : c=10 := Nat.pow_right_injective (by decide : 1 < 19) hc
  exact ⟨a,b,⟨hc' ▸ E⟩⟩

/-- With the last layer known, the p-rank and total group order determine
both remaining cyclic-factor multiplicities. -/
theorem layers_iff_first_and_order {p : ℕ} [hp : Fact p.Prime] (G : Type*) [AddCommGroup G]
    [Finite G] (hann : ∀ x : G, p^3 • x = 0) (a b c : ℕ)
    (hlast : Nat.card (LinearMap.range ((p^2 : ℕ) • (LinearMap.id : G →ₗ[ℤ] G))) = p^c) :
    Nonempty (G ≃+ Layers p a b c) ↔
      Nat.card (Killed p G) = p^(a+b+c) ∧ Nat.card G = p^(a+2*b+3*c) := by
  have first {i j l : ℕ} (e : G ≃+ Layers p i j l) :
      Nat.card (Killed p G) = p^(i+j+l) := by
    simpa using (layers_iff_counts G hann i j l).mp ⟨e⟩ |>.1
  have order {i j l : ℕ} (e : G ≃+ Layers p i j l) :
      Nat.card G = p^(i+2*j+3*l) := by
    rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card]
    simp [Layers,Fintype.card_fun,pow_add,pow_mul,mul_assoc]
  constructor
  · rintro ⟨e⟩
    exact ⟨first e,order e⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨i,j,l,⟨e⟩⟩ := three_layers_of_annihilator G hann
    have hl := Nat.pow_right_injective hp.out.one_lt ((last_card_of_layers e).symm.trans hlast)
    have hsum := Nat.pow_right_injective hp.out.one_lt ((first e).symm.trans h₁)
    have horder := Nat.pow_right_injective hp.out.one_lt ((order e).symm.trans h₂)
    have hi : i=a := by omega
    have hj : j=b := by omega
    exact ⟨hi ▸ hj ▸ hl ▸ e⟩

/-- The exceptional p=19 classification is equivalent to two concrete counts:
the residue p-rank and the ordinary spanning-tree valuation. -/
theorem Nineteen.exceptional_classification_iff (t : ZMod 19) (h : Exceptional t) :
    Nonempty (Primary 19 t ≃+ Layers 19 369 51 10) ↔
    Nat.card (Killed 19 (Primary 19 t)) = 19^430 ∧
      (Nat.card (Kirchhoff.UndirectedTrees t)).factorization 19 = 501 := by
  letI := critical_finite (by decide : 5 ≤ 19) t
  have hann : ∀ x : Primary 19 t, (19^3 : ℕ) • x = 0 :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp
      (dvd_of_eq (Nineteen.exceptional_exponent t h))
  have tree : Nat.card (Primary 19 t) =
      19^(Nat.card (Kirchhoff.UndirectedTrees t)).factorization 19 := by
    rw [Kirchhoff.undirected_matrix_tree (by decide : 5 ≤ 19) t]
    exact primary_card 19 (CriticalGroup 19 t)
  rw [layers_iff_first_and_order _ hann 369 51 10 (Nineteen.exceptional_last_card t h),tree]
  rw [show 369 + 51 + 10 = 430 by decide, show 369 + 2*51 + 3*10 = 501 by decide]
  exact and_congr_right fun _ => ⟨fun eq => Nat.pow_right_injective (by decide : 1 < 19) eq,
    fun eq => congrArg (fun n : ℕ => 19^n) eq⟩

end Heisenberg
