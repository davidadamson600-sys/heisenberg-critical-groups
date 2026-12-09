import Heisenberg.ResidueKernel
import Heisenberg.InversePairing

/-!
For residue rank, solve the harmonic equation slice by slice in x.
A certificate supplies 38 propagated columns with values in a ring D
representing cyclic central translations. Only the initial coordinates
need to be invertible. The closing matrix measures periodicity.
-/

namespace Heisenberg.ResidueTransfer

open Fourier InversePairing

variable {p : ℕ} [Fact p.Prime]

abbrev Full (t : ZMod p) := LinearMap.ker (scalarLap (k := ZMod p) t).mulVecLin
abbrev Reduced (t : ZMod p) := LinearMap.ker (reduced (k := ZMod p) t).mulVecLin

private theorem const_harmonic (hp : 5 ≤ p) (t c : ZMod p) :
    (scalarLap t).mulVec (fun _ => c) = 0 := by
  funext v
  simp [scalarLap_apply hp,nsmul_eq_mul]

private theorem pin_harmonic (hp : 5 ≤ p) (t : ZMod p) (x : Reduced t) :
    (scalarLap t).mulVec (pin x.val) = 0 := by
  have ho : pin x.val (origin p) = 0 := by simp [pin]
  have he : (fun j : NonRoot p => pin x.val j.val) = x.val := funext fun j => dif_neg j.property
  have hn (i : NonRoot p) : (scalarLap t).mulVec (pin x.val) i.val = 0 := by
    rw [restricted_action _ _ ho,he]
    exact congrFun (show (reduced t).mulVec x.val = 0 from x.property) i
  have hs := sum_lap hp t (pin x.val)
  rw [←(Equiv.optionSubtypeNe (origin p)).sum_comp,Fintype.sum_option] at hs
  simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,hn,
    Finset.sum_const_zero,add_zero] at hs
  funext v
  by_cases hv : v=origin p
  · subst v; exact hs
  · exact hn ⟨v,hv⟩

/-- Even in characteristic p the constant solutions are an independent
coordinate, by pinning the potential at the deleted vertex. -/
noncomputable def fullEquiv (hp : 5 ≤ p) (t : ZMod p) :
    Full t ≃ Reduced t × ZMod p where
  toFun f := (⟨fun i => f.val i.val - f.val (origin p),by
    let b := f.val - (fun _ => f.val (origin p))
    have hf : (scalarLap t).mulVec f.val = 0 := f.property
    have hb : (scalarLap t).mulVec b = 0 := by
      simp [b,Matrix.mulVec_sub,hf,const_harmonic hp]
    have ho : b (origin p)=0 := by simp [b]
    change (reduced t).mulVec (fun j => b j.val) = 0
    funext i
    rw [← restricted_action t b ho]
    exact congrFun hb i.val⟩, f.val (origin p))
  invFun x := ⟨pin x.1.val + fun _ => x.2,by
    change (scalarLap t).mulVec (pin x.1.val + fun _ => x.2) = 0
    rw [Matrix.mulVec_add,pin_harmonic hp t x.1,const_harmonic hp,add_zero]⟩
  left_inv f := by
    apply Subtype.ext
    funext v
    by_cases hv : v=origin p <;> simp [pin,hv]
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [pin,i.property]
    · simp [pin]

theorem full_card (hp : 5 ≤ p) (t : ZMod p) :
    Nat.card (Killed p (Primary p t))*p = Nat.card (Full t) := by
  rw [Nat.card_congr (fullEquiv hp t), Nat.card_prod,Nat.card_zmod,
    Nat.card_congr (ResidueKernel.graphFirstEquiv hp t)]
  rfl

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

abbrev Slice (p : ℕ) := ZMod p → ZMod p → ZMod p

def sliceAt (f : Vertex p → ZMod p) (x : ZMod p) : Slice p := fun y z => f (x,y,z)

/-- The three successive x-slices are v, u, w in that order. -/
def Recurrence (t x : ZMod p) (u v w : Slice p) : Prop :=
  ∀ y z : ZMod p, w y z + w (y+1) (z+x+t) =
    6*u y z - u (y+1) (z+x) - u (y-1) (z-x) - v y z - v (y-1) (z-x+1-t)

theorem full_iff (hp : 5 ≤ p) (t : ZMod p) (f : Vertex p → ZMod p) :
    f ∈ Full t ↔ ∀ i, Recurrence t i (sliceAt f i) (sliceAt f (i-1)) (sliceAt f (i+1)) := by
  change (scalarLap t).mulVec f = 0 ↔ _
  constructor
  · intro h i y z
    have he := congrFun h (i,y,z)
    simp [scalarLap_apply hp,Fin.sum_univ_succ,six,stepA,stepB,stepC,backA,backB,backC] at he
    simp only [sliceAt]
    linear_combination -he
  · intro h
    funext ⟨i,y,z⟩
    have he := h i y z
    simp only [sliceAt] at he
    simp [scalarLap_apply hp,Fin.sum_univ_succ,six,stepA,stepB,stepC,backA,backB,backC]
    linear_combination -he

private theorem next_unique (t x : ZMod 19) {u v w w' : Slice 19}
    (h : Recurrence t x u v w) (h' : Recurrence t x u v w') : w=w' := by
  let g := w-w'
  have he (y z : ZMod 19) : g (y+1) (z+x+t) = -g y z := by
    simp only [g,Pi.sub_apply]
    linear_combination h y z - h' y z
  funext y z
  have it (n : ℕ) : g (y+n) (z+n*(x+t)) = (-1)^n * g y z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc,add_mul,one_mul,←add_assoc,←add_assoc,he,ih,pow_succ]
      ring
  have hh : g y z = -g y z := by
    simpa only [ZMod.natCast_self,zero_mul,add_zero,
      show (-1:ZMod 19)^19 = -1 by decide,neg_one_mul] using it 19
  exact sub_eq_zero.mp ((by decide : ∀ a : ZMod 19, a = -a → a=0) _ hh)

variable {D : Type*} [CommRing D]

abbrev Coeff (D : Type*) := Fin 38 → D
abbrev Columns (D : Type*) := ℕ → ZMod 19 → Fin 38 → D
abbrev RowMatrix (D : Type*) := Matrix (Fin 38) (Fin 38) D

private def rowIndex : Fin 2 × ZMod 19 ≃ Fin 38 where
  toFun a := Fin.ofNat' 38 (19*a.1.val+a.2.val)
  invFun i := (Fin.ofNat' 2 (i.val/19),(i.val:ZMod 19))
  left_inv := by decide
  right_inv := by decide

def Propagated (t : ZMod 19) (r : D) (F : Columns D) : Prop :=
  ∀ i : ℕ, i < 19 → ∀ (y : ZMod 19) (j : Fin 38),
    F (i+2) y j + r^((i:ZMod 19)+t).val * F (i+2) (y+1) j =
      6 * F (i+1) y j - r^(i:ZMod 19).val * F (i+1) (y+1) j -
      r^(-(i:ZMod 19)).val * F (i+1) (y-1) j - F i y j -
      r^(-(i:ZMod 19)+1-t).val * F i (y-1) j

def StartRows (F : Columns D) (initial : RowMatrix D) : Prop :=
  ∀ (s : Fin 2) (y : ZMod 19) j,
    initial (Fin.ofNat' 38 (19*s.val+y.val)) j = F s.val y j

def ClosingRows (F : Columns D) (closing : RowMatrix D) : Prop :=
  ∀ (s : Fin 2) (y : ZMod 19) j,
    closing (Fin.ofNat' 38 (19*s.val+y.val)) j = F (19+s.val) y j - F s.val y j

def ShiftLaw (r : D) (θ : (ZMod 19 → ZMod 19) ≃+ D) : Prop :=
  ∀ (a : ZMod 19) (u : ZMod 19 → ZMod 19), θ (fun z => u (z+a)) = r^a.val * θ u

private def value (F : Columns D) (a : Coeff D) (n : ℕ) (y : ZMod 19) : D :=
  ∑ j, F n y j * a j

private def seqSlice (θ : (ZMod 19 → ZMod 19) ≃+ D) (F : Columns D) (a : Coeff D)
    (n : ℕ) : Slice 19 := fun y => θ.symm (value F a n y)

private theorem seq_rec (t : ZMod 19) (r : D) (θ : (ZMod 19 → ZMod 19) ≃+ D)
    (shift : ShiftLaw r θ) (F : Columns D) (hrec : Propagated t r F)
    (a : Coeff D) (n : ℕ) (hn : n<19) :
    Recurrence t n (seqSlice θ F a (n+1)) (seqSlice θ F a n) (seqSlice θ F a (n+2)) := by
  let U := seqSlice θ F a
  have six (g : ZMod 19 → ZMod 19) :
      θ (fun z => 6*g z) = 6 * θ g := by
    rw [show (fun z => 6 * g z) = (6:ℕ) • g by funext z; simp [nsmul_eq_mul],map_nsmul]
    simp [nsmul_eq_mul]
  have hu (m : ℕ) (y : ZMod 19) : θ (U m y) = value F a m y := θ.apply_symm_apply _
  intro y z
  have he : U (n+2) y + (fun z => U (n+2) (y+1) (z+((n:ZMod 19)+t))) =
      (fun z => 6*U (n+1) y z) -
      (fun z => U (n+1) (y+1) (z+n)) - (fun z => U (n+1) (y-1) (z+ -(n:ZMod 19))) -
      U n y - (fun z => U n (y-1) (z+ (-(n:ZMod 19)+1-t))) := by
    apply θ.injective
    rw [map_add,map_sub,map_sub,map_sub,map_sub,six,shift,shift,shift,shift]
    simp only [hu,value,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [add_mul,sub_mul,mul_assoc] using congrArg (fun b => b*a j) (hrec n hn y j)
  simpa only [Pi.add_apply,Pi.sub_apply,sub_eq_add_neg,add_assoc,U] using congrFun he z

private def encoded (θ : (ZMod 19 → ZMod 19) ≃+ D) (u v : Slice 19) : Coeff D :=
  fun i =>
    let sy := rowIndex.symm i
    if sy.1 = 0 then θ (u sy.2) else θ (v sy.2)

private theorem initial_iff (θ : (ZMod 19 → ZMod 19) ≃+ D)
    (F : Columns D) (initial : RowMatrix D) (hstart : StartRows F initial)
    (a : Coeff D) (u v : Slice 19) :
    initial.mulVec a = encoded θ u v ↔
      seqSlice θ F a 0 = u ∧ seqSlice θ F a 1 = v := by
  have hh (s : Fin 2) (y : ZMod 19) :
      initial.mulVec a (rowIndex (s,y)) = value F a s.val y := by
    unfold Matrix.mulVec dotProduct value
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun b => b*a j) (hstart s y j)
  constructor
  · intro h
    constructor
    · funext y
      have he := (hh 0 y).symm.trans (congrFun h (rowIndex (0,y)))
      simpa [seqSlice,encoded] using congrArg θ.symm he
    · funext y
      have he := (hh 1 y).symm.trans (congrFun h (rowIndex (1,y)))
      simpa [seqSlice,encoded] using congrArg θ.symm he
  · rintro ⟨hu,hv⟩
    funext i
    obtain ⟨⟨s,y⟩,rfl⟩ := rowIndex.surjective i
    rw [hh,encoded,rowIndex.symm_apply_apply]
    subst u; subst v
    fin_cases s <;> simp [seqSlice]

private theorem closing_iff (θ : (ZMod 19 → ZMod 19) ≃+ D)
    (F : Columns D) (closing : RowMatrix D) (hclose : ClosingRows F closing)
    (a : Coeff D) :
    a ∈ LinearMap.ker closing.mulVecLin ↔
      seqSlice θ F a 19 = seqSlice θ F a 0 ∧ seqSlice θ F a 20 = seqSlice θ F a 1 := by
  have hh (s : Fin 2) (y : ZMod 19) :
      closing.mulVec a (rowIndex (s,y)) = value F a (19+s.val) y - value F a s.val y := by
    unfold value Matrix.mulVec dotProduct
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←sub_mul]
    exact congrArg (fun b => b*a j) (hclose s y j)
  change closing.mulVec a = 0 ↔ _
  constructor
  · intro h
    constructor
    · funext y
      exact congrArg θ.symm (sub_eq_zero.mp ((hh 0 y).symm.trans (congrFun h _)))
    · funext y
      exact congrArg θ.symm (sub_eq_zero.mp ((hh 1 y).symm.trans (congrFun h _)))
  · rintro ⟨h₀,h₁⟩
    funext i
    obtain ⟨⟨s,y⟩,rfl⟩ := rowIndex.surjective i
    rw [hh]
    apply sub_eq_zero.mpr
    fin_cases s
    · exact θ.symm.injective (congrFun h₀ y)
    · exact θ.symm.injective (congrFun h₁ y)

private def readSolution (U : ℕ → Slice 19) (v : Vertex 19) : ZMod 19 :=
  U (v.1.val+1) v.2.1 v.2.2

private theorem previous (U : ℕ → Slice 19) (h₀ : U 19 = U 0) (i : ZMod 19) :
    sliceAt (readSolution U) (i-1) = U i.val := by
  change U ((i-1).val+1) = _
  have cases : ∀ j : ZMod 19, (j-1).val+1 = j.val ∨
      ((j-1).val+1 = 19 ∧ j.val = 0) := by decide
  rcases cases i with h|⟨h,h'⟩
  · rw [h]
  · rw [h,h',h₀]

private theorem following (U : ℕ → Slice 19) (h₁ : U 20 = U 1) (i : ZMod 19) :
    sliceAt (readSolution U) (i+1) = U (i.val+2) := by
  change U ((i+1).val+1) = _
  have cases : ∀ j : ZMod 19, (j+1).val+1 = j.val+2 ∨
      ((j+1).val+1 = 1 ∧ j.val+2 = 20) := by decide
  rcases cases i with h|⟨h,h'⟩
  · rw [h]
  · rw [h,h',h₁]

private theorem periodic_solution (t : ZMod 19) (U : ℕ → Slice 19)
    (h : ∀ n : ℕ, n < 19 → Recurrence t n (U (n+1)) (U n) (U (n+2)))
    (h₀ : U 19 = U 0) (h₁ : U 20 = U 1) :
    readSolution U ∈ Full t := by
  apply (full_iff (by decide) t _).mpr
  intro i
  rw [previous U h₀,following U h₁]
  have he := h i.val i.val_lt
  rw [ZMod.natCast_zmod_val] at he
  exact he

private theorem tracks (t : ZMod 19) (U : ℕ → Slice 19)
    (h : ∀ n : ℕ, n < 19 → Recurrence t n (U (n+1)) (U n) (U (n+2)))
    (f : Full t) (h₀ : U 0 = sliceAt f.val (-1)) (h₁ : U 1 = sliceAt f.val 0)
    (n : ℕ) (hn : n ≤ 19) :
    U n = sliceAt f.val ((n:ZMod 19)-1) ∧ U (n+1) = sliceAt f.val n := by
  induction n with
  | zero => simpa using And.intro h₀ h₁
  | succ n ih =>
    obtain ⟨hv,hu⟩ := ih (by omega)
    constructor
    · simpa using hu
    · have he := h n hn
      rw [hu,hv] at he
      have hf := (full_iff (by decide) t f.val).mp f.property (n:ZMod 19)
      simpa using next_unique _ _ he hf

/-- A set of propagated columns with invertible initial data identifies all
residue harmonic functions with the kernel of its closing discrepancy. -/
noncomputable def transferEquiv (t : ZMod 19) (r : D)
    (θ : (ZMod 19 → ZMod 19) ≃+ D) (shift : ShiftLaw r θ)
    (F : Columns D) (initial closing : RowMatrix D) (hinv : Function.Bijective initial.mulVec)
    (hstart : StartRows F initial) (hclose : ClosingRows F closing) (hrec : Propagated t r F) :
    LinearMap.ker closing.mulVecLin ≃ Full t := by
  let U := seqSlice θ F
  have hs := seq_rec t r θ shift F hrec
  have per (a : LinearMap.ker closing.mulVecLin) :=
    (closing_iff θ F closing hclose a.val).mp a.property
  let f : LinearMap.ker closing.mulVecLin → Full t := fun a =>
    ⟨readSolution (U a.val),periodic_solution t _ (hs a.val) (per a).1 (per a).2⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    have start (x : LinearMap.ker closing.mulVecLin) :
        initial.mulVec x.val = encoded θ (sliceAt (f x).val (-1)) (sliceAt (f x).val 0) := by
      apply (initial_iff θ F initial hstart _ _ _).mpr
      constructor
      · simpa only [zero_sub,ZMod.val_zero] using (previous (U x.val) (per x).1 0).symm
      · rfl
    apply Subtype.ext
    apply hinv.1
    rw [start a,start b,he]
  · intro g
    obtain ⟨a,ha⟩ := hinv.2 (encoded θ (sliceAt g.val (-1)) (sliceAt g.val 0))
    obtain ⟨h₀,h₁⟩ := (initial_iff θ F initial hstart _ _ _).mp ha
    have htrack := tracks t (U a) (hs a) g h₀ h₁
    have hclosed : a ∈ LinearMap.ker closing.mulVecLin := by
      apply (closing_iff θ F closing hclose _).mpr
      have h := htrack 19 le_rfl
      change U a 19 = U a 0 ∧ U a 20 = U a 1
      rw [show U a 0 = _ from h₀,show U a 1 = _ from h₁]
      simpa only [ZMod.natCast_self,zero_sub] using h
    refine ⟨⟨a,hclosed⟩,Subtype.ext ?_⟩
    funext ⟨i,y,z⟩
    have h := (htrack i.val i.val_lt.le).2
    rw [ZMod.natCast_zmod_val] at h
    exact congrFun (congrFun h y) z

theorem transfer_card (t : ZMod 19) (r : D) (θ : (ZMod 19 → ZMod 19) ≃+ D)
    (shift : ShiftLaw r θ) (F : Columns D) (initial closing : RowMatrix D)
    (hinv : Function.Bijective initial.mulVec) (hstart : StartRows F initial)
    (hclose : ClosingRows F closing) (hrec : Propagated t r F) :
    Nat.card (Killed 19 (Primary 19 t)) * 19 = Nat.card (LinearMap.ker closing.mulVecLin) := by
  rw [full_card (by decide) t]
  exact Nat.card_congr (transferEquiv t r θ shift F initial closing hinv hstart hclose hrec).symm

end Heisenberg.ResidueTransfer
