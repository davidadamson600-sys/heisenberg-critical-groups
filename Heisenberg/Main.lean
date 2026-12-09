import Heisenberg.TraceBoundary
import Heisenberg.CentralGraph
import Heisenberg.ComparisonExists
import Heisenberg.UniformTree
import Heisenberg.AbelianPerfect
import Heisenberg.CentralAdjugate
import Heisenberg.CentralDifferences
import Heisenberg.CentralRank
import Heisenberg.GridSymbols
import Heisenberg.HorizontalRank
import Heisenberg.IntegralSplitting
import Heisenberg.WeightedProfile
import Heisenberg.TreeProduct
import Heisenberg.NonlinearPerturbation
import Heisenberg.LastMultiplicity
import Heisenberg.AbelianPairing
import Heisenberg.LadderPairing
import Heisenberg.SpectralLattice
import Heisenberg.InversePairing
import Heisenberg.InvariantFactors
import Heisenberg.AbelianValuation
import Heisenberg.NineteenLayer
import Heisenberg.GreenLayer
import Heisenberg.NineteenTop
import Heisenberg.Kirchhoff
import Heisenberg.CyclotomicTrace
import Heisenberg.FilteredSymbol
import Heisenberg.AbelianLattice
import Heisenberg.TorsionCounts
import Heisenberg.Perturbation
import Heisenberg.Nineteen
import Heisenberg.BranchBounds
import Heisenberg.FourierPairing
import Heisenberg.Five
import Heisenberg.Annihilator
import Heisenberg.Abelian
import Heisenberg.Oscillator
import Heisenberg.Ladder
import Heisenberg.PrimaryQuotient
import Heisenberg.GraphOrder
import Heisenberg.Weyl
import Heisenberg.Moments
import Heisenberg.Connectivity
import Heisenberg.Certificates
import Heisenberg.Lattice
import Heisenberg.Twist
import Heisenberg.Residues
import Heisenberg.Splitting
import Heisenberg.Filtration
import Heisenberg.Arithmetic
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.Fintype.BigOperators

namespace Heisenberg

abbrev Model {p : ℕ} (t : ZMod p) := Layers p (m₁ t) (m₂ t) (m₃ p)

/-- The classification for a single prime and twist. -/
def ClassificationStatement (p : ℕ) [Fact p.Prime] (t : ZMod p) : Prop :=
  Nonempty (Primary p t ≃+ Model t)

/-- Global statement of the classification, including the original lower bound. -/
def UniformClassification : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ t : ZMod p, ClassificationStatement p t

private theorem annihilate_zmod {n a : ℕ} (h : n ∣ a) (x : ZMod n) : a • x = 0 := by
  rw [nsmul_eq_mul, (ZMod.natCast_zmod_eq_zero_iff_dvd a n).mpr h, zero_mul]

private theorem cyclic_product_annihilators (u v w l m n a : ℕ) (hn : 0<n)
    (hu : u ∣ w) (hv : v ∣ w) :
    (∀ x : (Fin l → ZMod u) × (Fin m → ZMod v) × (Fin n → ZMod w), a • x = 0) ↔ w ∣ a := by
  constructor
  · intro h
    let i : Fin n := ⟨0,hn⟩
    let z : (Fin l → ZMod u) × (Fin m → ZMod v) × (Fin n → ZMod w) := (0,0,fun _ => 1)
    have hz : a • (1 : ZMod w) = 0 := congrArg (fun x => x.2.2 i) (h z)
    rw [nsmul_eq_mul, mul_one] at hz
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd a w).mp hz
  · intro h x
    exact Prod.ext (funext (fun i => annihilate_zmod (hu.trans h) (x.1 i)))
      (Prod.ext (funext (fun i => annihilate_zmod (hv.trans h) (x.2.1 i)))
        (funext (fun i => annihilate_zmod h (x.2.2 i))))

/-- Characterizes all simultaneous annihilators of the product. -/
theorem model_annihilators {p : ℕ} (t : ZMod p) (a : ℕ) :
    (∀ x : Model t, a • x = 0) ↔ p^3 ∣ a :=
  cyclic_product_annihilators p (p^2) (p^3) _ _ _ a (m₃_pos p)
    (dvd_pow_self p (by decide : 3 ≠ 0)) (pow_dvd_pow p (by decide : 2 ≤ 3))

theorem model_exponent {p : ℕ} (t : ZMod p) : AddMonoid.exponent (Model t) = p^3 := by
  apply Nat.dvd_antisymm
  · exact (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero).mpr
      ((model_annihilators t _).mpr dvd_rfl)
  · exact (model_annihilators t _).mp
      ((AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero).mp dvd_rfl)

theorem model_card {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    Fintype.card (Model t) = p ^ (m₁ t + 2*m₂ t + 3*m₃ p) := by
  simp [Model, Layers, Fintype.card_fun, pow_add, pow_mul, mul_assoc]

/-- For every graph in the problem, the order of its actual primary subgroup
is exactly the p-part of the ordinary undirected spanning-tree count. -/
theorem primary_card_tree_part {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) :
    Nat.card (Primary p t) = p^(Nat.card (Kirchhoff.UndirectedTrees t)).factorization p := by
  letI := critical_finite hp t
  rw [Kirchhoff.undirected_matrix_tree hp t]
  exact primary_card p (CriticalGroup p t)

/-- An exact reduction of the uniform classification to concrete
torsion counts on the actual integral primary subgroup. -/
theorem classification_iff_torsion_counts {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) :
    ClassificationStatement p t ↔
      (∀ x : Primary p t, p^3 • x = 0) ∧
      Nat.card (Killed (p^1) (Primary p t)) = p^(m₁ t + m₂ t + m₃ p) ∧
      Nat.card (Killed (p^2) (Primary p t)) = p^(m₁ t + 2*m₂ t + 2*m₃ p) ∧
      Nat.card (Killed (p^3) (Primary p t)) = p^(m₁ t + 2*m₂ t + 3*m₃ p) := by
  letI := critical_finite hp t
  constructor
  · rintro ⟨e⟩
    have h (x : Primary p t) : p^3 • x = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero]
      exact (model_annihilators t _).mpr dvd_rfl (e x)
    exact ⟨h,(layers_iff_counts (Primary p t) h _ _ _).mp ⟨e⟩⟩
  · rintro ⟨h,hcounts⟩
    exact (layers_iff_counts (Primary p t) h _ _ _).mpr hcounts

/-- The actual primary order, derived from the undirected tree count. -/
theorem primary_order_formula {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) :
    Nat.card (Primary p t) = p^(m₁ t + 2*m₂ t + 3*m₃ p) := by
  rw [primary_card_tree_part hp,spanning_tree_valuation hp]

theorem different_depth_not_isomorphic {p : ℕ} [hp' : Fact p.Prime] (hp : 5 ≤ p)
    (u v : ZMod p) (h : depth u ≠ depth v) : ¬ Nonempty (Primary p u ≃+ Primary p v) := by
  rintro ⟨e⟩
  have hc := Nat.card_congr e.toEquiv
  rw [primary_order_formula hp,primary_order_formula hp] at hc
  have he := Nat.pow_right_injective hp'.out.one_lt hc
  have h₁ := weighted_count hp u
  have h₂ := weighted_count hp v
  rw [he] at h₁
  have H := Nat.add_left_cancel (Nat.add_right_cancel (h₁.symm.trans h₂))
  exact h (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right hp'.out.pos H))

theorem classification_five (t : ZMod 5) : ClassificationStatement 5 t := Five.classification t

theorem classification_seven (t : ZMod 7) : ClassificationStatement 7 t := Seven.classification t

theorem classification_nineteen_exceptional (t : ZMod 19) (ht : Exceptional t) :
    ClassificationStatement 19 t := by
  have h := Nineteen.exceptional_classification t ht
  unfold ClassificationStatement Model
  rcases (exceptional_19 t).mp ht with rfl|rfl <;> exact h

/-- The residual rank criterion after the small and exceptional cases. -/
theorem uniform_iff_first_count :
    UniformClassification ↔ ∀ (p : ℕ) [Fact p.Prime], 11 ≤ p → ∀ t : ZMod p, depth t ≤ 4 →
      Nat.card (Killed p (Primary p t)) = p^(m₁ t + m₂ t + m₃ p) := by
  constructor
  · intro h p fp hp t _
    exact (classification_iff_first_count (by omega) t).mp (h p (by omega) t)
  · intro h p fp hp t
    rcases prime_cases hp with rfl|rfl|hl
    · exact classification_five t
    · exact classification_seven t
    · by_cases he : p=19
      · subst p
        by_cases ht : Exceptional t
        · exact classification_nineteen_exceptional t ht
        · exact (classification_iff_first_count hp t).mpr (h 19 hl t (by simp [depth,ht]))
      · exact (classification_iff_first_count hp t).mpr
          (h p hl t (by unfold depth; split_ifs <;> omega))

/-- The integral inverse pairings determine all three multiplicities from
p=7 on, including the depth-six case. -/
theorem classification_ge_seven {p : ℕ} [Fact p.Prime] (hp : 7≤p) (t : ZMod p) :
    Nonempty (Primary p t ≃+ Layers p (m₁ t) (m₂ t) (m₃ p)) := by
  have h5 : 5≤p := by omega
  obtain ⟨K,R,k,a,b,c,d,e,f,D,ω,κ,hω,hκ⟩ := CentralCharacter.exists_comparison h5 t
  exact CentralCharacter.Comparison.classification_of_rows h5 hp ω κ hω hκ
    (fun _ hs ha hr => CentralRank.graph_realization h5 hs ha hr) D

/-- The complete classification for the original graph and reduced
integer presentation, for all primes at least five. -/
theorem classification {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) :
    Nonempty (Primary p t ≃+
      ((Fin (m₁ t) → ZMod p) × (Fin (m₂ t) → ZMod (p^2)) × (Fin (m₃ p) → ZMod (p^3)))) := by
  rcases prime_cases hp with rfl|rfl|hl
  · exact Five.classification t
  · exact classification_ge_seven le_rfl t
  · exact classification_ge_seven (by omega) t

theorem uniform_classification : UniformClassification :=
  fun _ _ hp t => classification hp t

/-- A chosen additive isomorphism, with the three powers explicit. -/
noncomputable def classificationEquiv {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) :
    Primary p t ≃+
      ((Fin (m₁ t) → ZMod p) × (Fin (m₂ t) → ZMod (p^2)) × (Fin (m₃ p) → ZMod (p^3))) :=
  (classification hp t).some

theorem isomorphic_iff_exceptional {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (u v : ZMod p) :
    Nonempty (Primary p u ≃+ Primary p v) ↔ (Exceptional u ↔ Exceptional v) := by
  constructor
  · intro e
    have h : depth u = depth v := Classical.byContradiction
      (fun ne => different_depth_not_isomorphic hp u v ne e)
    by_cases hu : Exceptional u <;> by_cases hv : Exceptional v <;>
      simp [depth,hu,hv] at h ⊢ <;> split_ifs at h <;> contradiction
  · intro h
    obtain ⟨f⟩ := classification hp u
    obtain ⟨g⟩ := classification hp v
    have eq₁ : m₁ u = m₁ v := by simp only [m₁,h]
    have eq₂ : m₂ u = m₂ v := by simp only [m₂,h]
    rw [eq₁,eq₂] at f
    exact ⟨f.trans g.symm⟩

/-- Every three-layer decomposition of the actual primary group has
exactly the displayed multiplicities. -/
theorem multiplicities_unique {p : ℕ} [fp : Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p)
    {a b c : ℕ} (e : Primary p t ≃+ Layers p a b c) :
    a = m₁ t ∧ b = m₂ t ∧ c = m₃ p := by
  letI := critical_finite hp t
  obtain ⟨h₁,h₂,h₃⟩ := (layers_iff_counts _ (primary_annihilated hp t) a b c).mp ⟨e⟩
  obtain ⟨k₁,k₂,k₃⟩ := (layers_iff_counts _ (primary_annihilated hp t)
    (m₁ t) (m₂ t) (m₃ p)).mp (classification hp t)
  have h := Nat.pow_right_injective fp.out.one_lt (h₁.symm.trans k₁)
  have k := Nat.pow_right_injective fp.out.one_lt (h₂.symm.trans k₂)
  have l := Nat.pow_right_injective fp.out.one_lt (h₃.symm.trans k₃)
  omega

/-- No cyclic group of order p^j for j > 3 can even embed as a subgroup. -/
theorem no_higher_factor {p : ℕ} [fp : Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p)
    {j : ℕ} (hj : 3 < j) (f : ZMod (p^j) →+ Primary p t) :
    ¬ Function.Injective f := by
  intro hinj
  have h : p^3 • (1 : ZMod (p^j)) = 0 := by
    apply hinj
    rw [map_nsmul, map_zero, primary_annihilated hp t]
  rw [nsmul_eq_mul, mul_one] at h
  have hd := (ZMod.natCast_zmod_eq_zero_iff_dvd (p^3) (p^j)).mp h
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right fp.out.one_lt hj))
    (Nat.le_of_dvd (pow_pos fp.out.pos 3) hd)

end Heisenberg
