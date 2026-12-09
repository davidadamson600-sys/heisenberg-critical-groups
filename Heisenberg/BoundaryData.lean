import Heisenberg.BlockRepresentation
import Heisenberg.CentralCharacter
import Heisenberg.GridInitial
import Heisenberg.SplitMinor
import Heisenberg.IntegralSplitting

namespace Heisenberg.CentralRank

open Symbol LadderPairing AbelianValuation AbelianPairing CentralCharacter

/-- The residue formulas, tested directly on all integral inputs. The two
arguments are evaluated using the unstarred and starred block respectively. -/
structure TraceData (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p)
    (R k : Type*) [CommRing R] [Field k] [Algebra (ZMod p) k]
    (ι : Order p →+* R) (h : R) (ρ : R →+* k) where
  E : BlockOp p k
  T : BlockOp p k
  γ : k
  eig : hamiltonian * E = 0
  complement : hamiltonian * T = 1-E
  nonzero : γ≠0
  vanish : ∀ {i j : ℕ} (x y : Vertex p → ℤ),
    W (χ p) i (full (χ p) false x) → W (χ p) j (full (χ p) true y) →
    2*(depth t-2) < i+j → C x y=0
  trace : ∀ {i j : ℕ} (x y : Vertex p → ℤ),
    W (χ p) i (full (χ p) false x) → W (χ p) j (full (χ p) true y) →
    i+j=2*(depth t-2) →
    algebraMap (ZMod p) k (C x y) = γ * Matrix.trace
      (LinearMap.toMatrix' (GridSymbols.initial ι h ρ j (full (χ p) true y) *
        GridSymbols.initial ι h ρ i (full (χ p) false x) * E))

variable {p : ℕ} [Fact p.Prime] {t : ZMod p}
  {C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p}
  {R k : Type*} [CommRing R] [IsDomain R] [Field k] [Algebra (ZMod p) k]
  {ι : Order p →+* R} {h : R} {ρ : R →+* k}

/-- The row-space presentation can be chosen over the prime field. The
second input uses qrow, whose argument is the starred representation. -/
def HasRows (t : ZMod p) (C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V)
    (_ : FiniteDimensional (ZMod p) V) (F : Form (ZMod p) V)
    (D : Realization (χ p) t F) (qrow : BlockOp p (Order p) → V),
    (∀ u v, F u v=F v u) ∧ Function.Surjective (fun x => D.q (full (χ p) false x)) ∧
      (∀ x, qrow (full (χ p) true x) = D.q (full (χ p) false x)) ∧
      (∀ x y, F (D.q (full (χ p) false x)) (qrow (full (χ p) true y)) = C x y)

/-- Convert the starred and unstarred input formulas to a rank statement,
once the integral representation is surjective and star preserves weight. -/
theorem cardinality_from_words (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0)
    (hnorm : κ*(ω^2-ω)=1) (hρ : ρ h=0) (hψ : ι (root p)=1+h^2) (hne : 1+h^2≠1)
    (data : TraceData p t C R k ι h ρ) (rows : HasRows t C)
    (onto : ∀ s (u : BlockOp p (Order p)), W (χ p) 0 u → ∃ x, full (χ p) s x = u)
    (star : ∀ (x : Vertex p → ℤ) {j : ℕ}, W (χ p) j (full (χ p) false x) →
      W (χ p) j (full (χ p) true x)) : Nat.card (Set.range C)=p^((depth t-1)^2) := by
  obtain ⟨V,hadd,hmod,hfin,F,D,qrow,hs,hsur,hrow,hC⟩ := rows
  have rules := GridSymbols.rules ι h ρ (χ p) hρ (by rw [χ_one]; exact hψ) hne
  have hb : Nonempty (SplitBoundary D (depth t-2) k) := by
    refine ⟨{ initial := GridSymbols.initial ι h ρ
              unit_symbol := rules.unit_symbol
              center := rules.center
              phase := rules.phase
              shift := rules.shift
              product := rules.product
              qrow := qrow
              row_cover := ?_
              E := data.E
              T := data.T
              eig := data.eig
              complement := data.complement
              γ := data.γ
              nonzero := data.nonzero
              vanish := ?_
              trace := ?_ }⟩
    · intro i u hu
      obtain ⟨x,rfl⟩ := onto false u (weight_zero_degree hu)
      exact ⟨_,star x hu,hrow x⟩
    · intro i j u v hu hv hij
      obtain ⟨x,rfl⟩ := onto false u (weight_zero_degree hu)
      obtain ⟨y,rfl⟩ := onto true v (weight_zero_degree hv)
      rw [hC]
      exact data.vanish x y hu hv hij
    · intro i j u v hu hv hij
      obtain ⟨x,rfl⟩ := onto false u (weight_zero_degree hu)
      obtain ⟨y,rfl⟩ := onto true v (weight_zero_degree hv)
      rw [hC]
      exact data.trace x y hu hv hij
  obtain ⟨B⟩ := hb
  have hF := split_central_rank B hp ω κ hω hnorm hs
  have hq (x y : Vertex p → ℤ) :
      F (D.q (full (χ p) false x)) (D.q (full (χ p) false y))=C x y := by
    rw [←hrow y,hC]
  rw [IntegralSplitting.card_rows F _ hsur C hq,
    Module.natCard_eq_pow_finrank (K:=ZMod p),hF,Nat.card_eq_fintype_card,ZMod.card]

end Heisenberg.CentralRank
