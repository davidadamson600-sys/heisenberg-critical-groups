import Heisenberg.CentralAdjugate
import Heisenberg.GridSymbols

/-!
# Weighted trace against the central adjugate

The integral trace of a product of two words and the central adjugate
admits the full predicted power of h. Its leading coefficient is the trace
against the distinguished oscillator projector. This identity is proved
in an integral domain before taking the residue.
-/

namespace Heisenberg.GridSymbols

open ScaledGrid Symbol Matrix TreeProduct LadderPairing

variable {p : ℕ} [hp' : Fact p.Prime] {O R k : Type*} [CommRing O] [CommRing R]
  [IsDomain R] [Field k]

/-- Trace invariance needs no inverse for the integral evaluation matrix. -/
theorem trace_intertwine {ι : Type*} [Fintype ι] [DecidableEq ι] {A B V : Matrix ι ι R}
    (hV : V.det ≠ 0) (e : A * V = V * B) : A.trace = B.trace := by
  have eq := congrArg (fun M => Matrix.trace (M * adjugate V)) e
  dsimp only at eq
  rw [Matrix.mul_assoc A,mul_adjugate,Matrix.mul_smul,Matrix.mul_one,trace_smul,
    trace_mul_cycle V,adjugate_mul,Matrix.smul_mul,Matrix.one_mul,trace_smul] at eq
  exact mul_left_cancel₀ hV eq

omit [IsDomain R] in
private theorem trace_map {ι : Type*} [Fintype ι] [DecidableEq ι] (f : O →+* R)
    (A : Matrix ι ι O) : f A.trace = (f.mapMatrix A).trace := by
  simp [Matrix.trace,Matrix.diag,map_sum]

omit [IsDomain R] in
private theorem central_map (ι : O →+* R) (ζ : O) (t : ZMod p) :
    ι.mapMatrix (centralMatrix ζ t 1) = centralMatrix (ι ζ) t 1 := by
  ext i j
  change ι (centralMatrix ζ t 1 i j) = _
  unfold centralMatrix
  split_ifs <;> simp [map_ofNat]

omit [IsDomain R] in
private theorem sign_adjugate (hp : 5≤p) (A : Mat p R) : adjugate (-A) = adjugate A := by
  have he : Even (p-1) := by
    have ho := Nat.Prime.mod_two_eq_one_iff_ne_two.mpr (show p≠2 by omega)
    exact ⟨p/2,by omega⟩
  rw [←neg_one_smul R A,adjugate_smul,ZMod.card,he.neg_one_pow,one_smul]

theorem Lift.trace_adj {ι : O →+* R} {h : R} {i : ℕ} {u : BlockOp p O} {A : Mat p R}
    (a : Lift ι h i u A) (hp : 5≤p) (t : ZMod p) (ζ : O) (hz : ι ζ=1+h^2)
    (hV : (evaluation p h).det ≠ 0) (C : Mat p R)
    (hC : adjugate (-centralMatrix (1+h^2) t 1) * evaluation p h =
      evaluation p h * ((h^2)^(p-1) • adjugate C)) :
    ι (trace (LinearMap.toMatrix' u * adjugate (centralMatrix ζ t 1))) =
      h^(i+2*(p-1))*trace (A * adjugate C) := by
  rw [trace_map,map_mul,RingHom.map_adjugate,central_map,hz,←sign_adjugate hp,
    ←smul_eq_mul (h^(i+2*(p-1))) (trace (A * adjugate C)),←trace_smul]
  apply trace_intertwine hV
  change (base p ι u * adjugate (-centralMatrix (1+h^2) t 1)) * _ = _
  unfold Lift at a
  rw [Matrix.mul_assoc,hC,←Matrix.mul_assoc,a,Matrix.mul_assoc,
    Matrix.smul_mul,Matrix.mul_smul A,smul_smul,pow_add,pow_mul]

variable [Algebra (ZMod p) k]

omit [IsDomain R] [Algebra (ZMod p) k] in
private theorem trace_symbol (ι : O →+* R) (h : R) (ρ : R →+* k) (c : k)
    (E : BlockOp p k) (A : Mat p R) (he : (adjugate A).map ρ = c • LinearMap.toMatrix' E)
    (i j : ℕ) (u v : BlockOp p O) :
    ρ (trace (normalized ι h j v * normalized ι h i u * adjugate A)) =
      c*trace (LinearMap.toMatrix' (initial ι h ρ j v * initial ι h ρ i u * E)) := by
  rw [trace_map,map_mul,map_mul,LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul]
  change trace (_ * (adjugate A).map ρ) = c * trace
    (LinearMap.toMatrix' (Matrix.toLin' (ρ.mapMatrix (normalized ι h j v))) *
      LinearMap.toMatrix' (Matrix.toLin' (ρ.mapMatrix (normalized ι h i u))) * LinearMap.toMatrix' E)
  rw [he,Matrix.mul_smul,trace_smul,smul_eq_mul,LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_toLin']

/-- The valuation and boundary formula for the integral numerator, uniformly
for all pairs of words. The scalar and projector are chosen before the words. -/
theorem trace_numerator (hp : 5≤p) (t : ZMod p) (ω κ : k) (hω : ω^2+ω+1=0)
    (hnorm : κ*(ω^2-ω)=1) (ι : O →+* R) (h : R) (ρ : R →+* k) (ψ : AddChar (ZMod p) O)
    (hρ : ρ h=0) (hψ : ι (ψ 1)=1+h^2) (hne : 1+h^2 ≠ 1) (rules : Rules ι h ρ ψ) :
    ∃ c : k, c ≠ 0 ∧ ∃ E T : BlockOp p k, hamiltonian * E = 0 ∧ hamiltonian * T = 1-E ∧
      ∀ {i j : ℕ} {u v : BlockOp p O}, W ψ i u → W ψ j v →
        ∃ w : R, ι (trace (LinearMap.toMatrix' (v*u) * adjugate (centralMatrix (ψ 1) t 1))) =
          h^(i+j+2*(p-1))*w ∧
            ρ w = c*trace (LinearMap.toMatrix' (initial ι h ρ j v * initial ι h ρ i u * E)) := by
  have hz : (1+h^2)^p=1 := by
    rw [←hψ,←map_pow,←ψ.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  obtain ⟨A,hV,_,hC,_,c,hc,E,T,hE,hT,he⟩ :=
    normalized_adjugate hp ω κ hω hnorm ρ h hρ hz hne t
  refine ⟨c,hc,E,T,hE,hT,?_⟩
  intro i j u v hu hv
  have a := (rules.lift hv).mul (rules.lift hu)
  refine ⟨_,?_,trace_symbol ι h ρ c E A he i j u v⟩
  rw [Nat.add_comm i j]
  exact a.trace_adj hp t (ψ 1) hψ hV A hC

end Heisenberg.GridSymbols
