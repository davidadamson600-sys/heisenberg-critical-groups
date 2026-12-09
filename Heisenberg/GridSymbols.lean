import Heisenberg.GridGenerators
import Heisenberg.DividedExp
import Heisenberg.FilteredSymbol

/-!
# Integral weighted symbols

An operator in the original Fourier model has a lift at weight i when its
action on the scaled lattice is h^i times an integral matrix. Uniqueness
requires both cancellation by h and injectivity of the evaluation matrix.
-/

namespace Heisenberg.GridSymbols

open ScaledGrid Symbol

noncomputable section

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime] {O R k : Type*} [CommRing O] [CommRing R] [Field k]
  {ι : O →+* R} {h : R} {ρ : R →+* k}

def base (p : ℕ) [Fact p.Prime] (ι : O →+* R) : BlockOp p O →+* Mat p R :=
  ι.mapMatrix.comp LinearMap.toMatrixAlgEquiv'.toRingEquiv.toRingHom

theorem base_smul (s : O) (u : BlockOp p O) : base p ι (s • u) = ι s • base p ι u := by
  change ι.mapMatrix (LinearMap.toMatrixAlgEquiv' (s • u)) = _
  rw [map_smul,matrix_smul_map]
  rfl

def Lift (ι : O →+* R) (h : R) (i : ℕ) (u : BlockOp p O) (A : Mat p R) : Prop :=
  base p ι u * evaluation p h = evaluation p h * (h^i • A)

variable {i j : ℕ} {u v : BlockOp p O} {A B : Mat p R}

theorem Lift.zero (i : ℕ) : Lift ι h i (0:BlockOp p O) 0 := by
  simp [Lift]

theorem Lift.one : Lift ι h 0 (1:BlockOp p O) 1 := by simp [Lift]

theorem Lift.add (a : Lift ι h i u A) (b : Lift ι h i v B) :
    Lift ι h i (u+v) (A+B) := by
  unfold Lift at *
  rw [map_add,add_mul,a,b,smul_add,mul_add]

theorem Lift.neg (a : Lift ι h i u A) : Lift ι h i (-u) (-A) := by
  unfold Lift at *
  rw [map_neg,neg_mul,a,smul_neg,mul_neg]

theorem Lift.smul (a : Lift ι h i u A) (s : O) : Lift ι h i (s • u) (ι s • A) := by
  unfold Lift at *
  rw [base_smul,Matrix.smul_mul,a,←Matrix.mul_smul,smul_comm]

theorem Lift.scalar (s : O) : Lift ι h 0 (algebraMap O (BlockOp p O) s) (ι s • 1) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Lift.one.smul s

theorem Lift.mul (a : Lift ι h i u A) (b : Lift ι h j v B) :
    Lift ι h (i+j) (u*v) (A*B) := by
  unfold Lift at *
  rw [map_mul,mul_assoc,b,←mul_assoc,a,mul_assoc]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_add]
  rw [mul_comm (h^j)]

theorem Lift.down (a : Lift ι h (i+1) u A) : Lift ι h i u (h • A) := by
  unfold Lift at *
  rw [a,pow_succ,smul_smul]

theorem Lift.inv {g : (BlockOp p O)ˣ} [IsDomain R] (hv : (evaluation p h).det ≠ 0)
    (a : Lift ι h 0 (g:BlockOp p O) A) : Lift ι h 0 (↑g⁻¹:BlockOp p O) A⁻¹ := by
  unfold Lift at *
  rw [pow_zero,one_smul] at a ⊢
  have e := congrArg Matrix.det a
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm _ (evaluation p h).det] at e
  have ha : IsUnit A.det := by
    rw [←mul_left_cancel₀ hv e]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (g.isUnit.map _)
  apply (g.isUnit.map (base p ι)).mul_left_cancel
  rw [←mul_assoc,←map_mul,Units.mul_inv,map_one,one_mul,←mul_assoc,a,mul_assoc,
    Matrix.mul_nonsing_inv _ ha,mul_one]

theorem Lift.unique [IsDomain R] (hv : (evaluation p h).det ≠ 0) (hh : h≠0)
    (a : Lift ι h i u A) (b : Lift ι h i u B) : A=B := by
  have he := cancel_left hv ((Eq.symm a).trans b)
  ext x y
  exact mul_left_cancel₀ (pow_ne_zero i hh) (congrArg (fun M : Mat p R => M x y) he)

open Classical in
def normalized (ι : O →+* R) (h : R) (i : ℕ) (u : BlockOp p O) : Mat p R :=
  if he : ∃ A, Lift ι h i u A then he.choose else 0

def initial (ι : O →+* R) (h : R) (ρ : R →+* k) (i : ℕ) (u : BlockOp p O) : BlockOp p k :=
  Matrix.toLinAlgEquiv' (ρ.mapMatrix (normalized ι h i u))

theorem normalized_lift (a : ∃ A, Lift ι h i u A) : Lift ι h i u (normalized ι h i u) := by
  rw [normalized,dif_pos a]
  exact a.choose_spec

theorem Lift.initial_eq [IsDomain R] (hv : (evaluation p h).det ≠ 0) (hh : h≠0)
    (ρ : R →+* k) (a : Lift ι h i u A) :
    initial ι h ρ i u = Matrix.toLinAlgEquiv' (ρ.mapMatrix A) := by
  rw [initial,(normalized_lift ⟨A,a⟩).unique hv hh a]

abbrev W (ψ : AddChar (ZMod p) O) :=
  Weight shiftUnit (phaseUnit ψ) (scalarUnit ψ) (Symbol.coeffs O (BlockOp p O))

/-- Lifting the three differences suffices on all words, including inverses,
linear combinations over O and decreases of the stated weight. -/
theorem weight_lift [IsDomain R] {ψ : AddChar (ZMod p) O} (hv : (evaluation p h).det ≠ 0)
    (hs : ∃ A, Lift ι h 1 ((shiftUnit (p:=p) (O:=O) : BlockOp p O)-1) A)
    (hm : ∃ A, Lift ι h 1 ((phaseUnit ψ:BlockOp p O)-1) A)
    (hc : ∃ A, Lift ι h 2 ((scalarUnit ψ:BlockOp p O)-1) A)
    (hu : W ψ i u) : ∃ A, Lift ι h i u A := by
  induction hu with
  | scalar he =>
    obtain ⟨s,rfl⟩ := he
    exact ⟨_,Lift.scalar s⟩
  | group hg =>
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      rcases hg with rfl|rfl|rfl
      · obtain ⟨A,a⟩ := hs
        exact ⟨_,by simpa only [sub_add_cancel] using a.down.add Lift.one⟩
      · obtain ⟨A,a⟩ := hm
        exact ⟨_,by simpa only [sub_add_cancel] using a.down.add Lift.one⟩
      · obtain ⟨A,a⟩ := hc
        exact ⟨_,by simpa only [sub_add_cancel] using a.down.down.add Lift.one⟩
    | one => exact ⟨_,Lift.one⟩
    | mul g f _ _ a b =>
      obtain ⟨A,a⟩ := a
      obtain ⟨B,b⟩ := b
      exact ⟨_,a.mul b⟩
    | inv g _ a =>
      obtain ⟨A,a⟩ := a
      exact ⟨_,a.inv hv⟩
  | first => exact hs
  | second => exact hm
  | center => exact hc
  | zero i => exact ⟨_,Lift.zero _⟩
  | add _ _ a b =>
    obtain ⟨A,a⟩ := a
    obtain ⟨B,b⟩ := b
    exact ⟨_,a.add b⟩
  | neg _ a =>
    obtain ⟨A,a⟩ := a
    exact ⟨_,a.neg⟩
  | mul _ _ a b =>
    obtain ⟨A,a⟩ := a
    obtain ⟨B,b⟩ := b
    exact ⟨_,a.mul b⟩
  | down _ a =>
    obtain ⟨A,a⟩ := a
    exact ⟨_,a.down⟩

/-- The initial symbols of the scaled lattice in its monomial basis. -/
structure Rules (ι : O →+* R) (h : R) (ρ : R →+* k) (ψ : AddChar (ZMod p) O)
    [Algebra (ZMod p) k] : Prop where
  lift : ∀ {i u}, W ψ i u → Lift ι h i u (normalized ι h i u)
  unit_symbol : initial ι h ρ 0 (1:BlockOp p O)=1
  center : initial ι h ρ 2 ((scalarUnit ψ : BlockOp p O)-1)=1
  phase : initial ι h ρ 1 ((phaseUnit ψ : BlockOp p O)-1)=LadderPairing.raise
  shift : initial ι h ρ 1 ((shiftUnit (p:=p) (O:=O) : BlockOp p O)-1)=LadderPairing.lower (1:k)
  product : ∀ {i j u v}, W ψ i u → W ψ j v →
    initial ι h ρ (i+j) (u*v) = initial ι h ρ i u * initial ι h ρ j v
  add : ∀ {u v}, W ψ 1 u → W ψ 1 v →
    initial ι h ρ 1 (u+v) = initial ι h ρ 1 u + initial ι h ρ 1 v
  scalar : ∀ (s : O) {u}, W ψ 1 u → initial ι h ρ 1 (s • u) = ρ (ι s) • initial ι h ρ 1 u

end

end Heisenberg.GridSymbols
