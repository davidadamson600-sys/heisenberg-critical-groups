import Heisenberg.TreeValuation
import Heisenberg.CentralIntegral
import Heisenberg.GraphPairings
import Heisenberg.LastMultiplicity
import Heisenberg.ResidueKernel
import Heisenberg.FiveLayers
import Heisenberg.Five

/-!
Reduction to two independent scalar counts. The spanning-tree valuation
implies the exponent and highest multiplicity. Thus a single residue-field
count determines both other multiplicities. The prime five is supplied by
its complete integral certificates.
-/

namespace Heisenberg

open AbelianValuation TreeProduct InversePairing

variable {p : ℕ} [hp' : Fact p.Prime]

/-- A determinant-order bound suffices for the asserted top layer. -/
theorem certificate_of_block_order (hp : 5 ≤ p) (t : ZMod p)
    {d : ℕ} (hd : ExactPower (root p-1) (centralMatrix (root p) t 1).det d)
    (hlt : d < p-1+(p-1)) :
    ∃ (n : ℕ) (B : Matrix (NonRoot p) (NonRoot p) ℤ), ¬p ∣ n ∧
      reducedLaplacian p t * B = (p^3*n) • 1 ∧ B.transpose=B ∧
      Nat.card (IntegralLayers.image p B) = p^(m₃ p) ∧
      AddMonoid.exponent (Primary p t) = p^3 := by
  letI := order_domain p
  letI := order_charZero p
  let K := FractionRing (Order p)
  let ι := algebraMap (Order p) K
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  have hz : (ι (root p))^p = 1 := by rw [←map_pow,root_power,map_one]
  let ψ := rootChar (ι (root p)) hz
  have hψ : ψ≠0 := rootChar_nonzero hz (fun h => root_ne_one p (hi (by simpa using h)))
  have he : ψ 1 = ι (root p) := by
    change (ι (root p))^(1:ZMod p).val = _
    rw [ZMod.val_one'' hp'.out.ne_one,pow_one]
  apply GraphPairings.top_certificate hp t ψ hψ
  intro x y
  exact CentralIntegral.integral hp t ι hi ψ hψ he hd hlt _ _
    (GraphPairings.spread_sum x) (GraphPairings.spread_sum y)

/-- The order of the top multiplication image reads off the last
multiplicity, without computing a basis for the primary subgroup. -/
theorem top_of_tree_valuation (hp : 5 ≤ p) (t : ZMod p)
    (ht : (Nat.card (Kirchhoff.UndirectedTrees t)).factorization p = m₁ t + 2*m₂ t + 3*m₃ p) :
    AddMonoid.exponent (Primary p t) = p^3 ∧
      Nat.card (LinearMap.range ((p^2 : ℕ) • (LinearMap.id : Primary p t →ₗ[ℤ] Primary p t))) =
        p^(m₃ p) := by
  by_cases h : p=5
  · subst p
    exact ⟨Five.all_exponents t,last_card_of_layers (Five.classificationEquiv t)⟩
  have hp7 : 7 ≤ p := by
    have h6 : p≠6 := fun eq => (by decide : ¬ Nat.Prime 6) (eq ▸ hp'.out)
    omega
  letI := critical_finite hp t
  obtain ⟨n,B,hn,hB,_,hr,he⟩ := certificate_of_block_order hp t ((tree_valuation_iff hp t).mp ht)
    (CentralIntegral.depth_bound hp7 t)
  refine ⟨he,?_⟩
  have hc := IntegralLayers.image_card _ B hn (reduced_injective hp t) hB 1 (by decide)
  rw [pow_one,hr] at hc
  let f := (p^2 : ℕ) • (LinearMap.id : Primary p t →ₗ[ℤ] Primary p t)
  have hf := f.toAddMonoidHom.ker.card_mul_index
  rw [AddSubgroup.index_ker] at hf
  change Nat.card (Killed (p^2) (Primary p t)) * Nat.card (LinearMap.range f) =
    Nat.card (Primary p t) at hf
  haveI : Nonempty (Killed (p^2) (Primary p t)) := ⟨⟨0,smul_zero _⟩⟩
  exact Nat.mul_left_cancel (Nat.card_pos (α:=Killed (p^2) (Primary p t))) (hf.trans hc.symm)

/-- Two counts, on the actual graph, equivalent to the full additive
classification. The implication from right to left includes the exponent. -/
theorem classification_iff_first_and_trees (hp : 5 ≤ p) (t : ZMod p) :
    Nonempty (Primary p t ≃+ Layers p (m₁ t) (m₂ t) (m₃ p)) ↔
      Nat.card (Killed p (Primary p t)) = p^(m₁ t + m₂ t + m₃ p) ∧
      (Nat.card (Kirchhoff.UndirectedTrees t)).factorization p = m₁ t + 2*m₂ t + 3*m₃ p := by
  letI := critical_finite hp t
  have tree : Nat.card (Primary p t) = p^(Nat.card (Kirchhoff.UndirectedTrees t)).factorization p := by
    rw [Kirchhoff.undirected_matrix_tree hp t]
    exact primary_card p (CriticalGroup p t)
  constructor
  · rintro ⟨e⟩
    constructor
    · rw [Nat.card_congr (killedCongr p e)]
      simpa using killed_layers_card p 1 (m₁ t) (m₂ t) (m₃ p)
    · apply Nat.pow_right_injective hp'.out.one_lt
      dsimp only
      rw [←tree,Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card]
      simp [Layers,Fintype.card_fun,pow_add,pow_mul,mul_assoc]
  · rintro ⟨hfirst,ht⟩
    obtain ⟨he,hl⟩ := top_of_tree_valuation hp t ht
    have hann : ∀ x : Primary p t, p^3 • x = 0 :=
      AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp (dvd_of_eq he)
    exact (layers_iff_first_and_order _ hann _ _ _ hl).mpr ⟨hfirst,by rw [tree,ht]⟩

end Heisenberg
