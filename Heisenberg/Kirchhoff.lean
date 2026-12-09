import Heisenberg.GraphOrder
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Heisenberg.Kirchhoff

variable {V : Type*} [Fintype V] [DecidableEq V] (o : V)

abbrev Away := Lattice.Away o

def advance (f : Away o → V) (v : V) : V := if h : v=o then o else f ⟨v,h⟩

def Reaches (f : Away o → V) (v : V) : Prop := ∃ n : ℕ, (advance o f)^[n] v = o

/-- Each non-root vertex has one outgoing edge, and every path ends at the root. -/
def Rooted (f : Away o → V) : Prop := ∀ v, Reaches o f v

omit [Fintype V] in
private theorem reaches_root (f : Away o → V) : Reaches o f o := ⟨0,rfl⟩

omit [Fintype V] in
private theorem reaches_parent (f : Away o → V) (i : Away o) :
    Reaches o f (f i) ↔ Reaches o f i.val := by
  have he : advance o f i.val = f i := dif_neg i.property
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n+1, by rw [Function.iterate_succ_apply, he]; exact hn⟩
  · rintro ⟨n,hn⟩
    cases n with
    | zero => exact (i.property hn).elim
    | succ n =>
      rw [Function.iterate_succ_apply, he] at hn
      exact ⟨n,hn⟩

def edgeRow (i : Away o) (v : V) (j : Away o) : ℤ :=
  (if i=j then 1 else 0) - (if v=j.val then 1 else 0)

def edgeMatrix (f : Away o → V) : Matrix (Away o) (Away o) ℤ :=
  fun i j => edgeRow o i (f i) j

theorem edge_action (f : Away o → V) (y : V → ℤ) (h₀ : y o = 0) (i : Away o) :
    (edgeMatrix o f).mulVec (fun j => y j.val) i = y i.val - y (f i) := by
  simp only [Matrix.mulVec, dotProduct, edgeMatrix, edgeRow, sub_mul, ite_mul, one_mul,
    zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  congr 1
  by_cases ho : f i = o
  · have hne (j : Away o) : o ≠ j.val := Ne.symm j.property
    simp [ho,hne,h₀]
  · let a : Away o := ⟨f i,ho⟩
    have he (j : Away o) : (f i=j.val) ↔ a=j := by
      change a.val=j.val ↔ a=j
      exact Subtype.ext_iff.symm
    simp_rw [he]
    simp [a]

omit [Fintype V] in
private theorem tree_depth {f : Away o → V} (h : Rooted o f) (i j : Away o)
    (he : f i = j.val) : Nat.find (h j.val) < Nat.find (h i.val) := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.find (h i.val) = n+1 := by
    apply Nat.exists_eq_succ_of_ne_zero
    intro hz
    have hh := Nat.find_spec (h i.val)
    rw [hz] at hh
    exact i.property hh
  have hh := Nat.find_spec (h i.val)
  rw [hn, Function.iterate_succ_apply, show advance o f i.val = f i from dif_neg i.property,he] at hh
  rw [hn]
  exact Nat.lt_succ_of_le (Nat.find_min' (h j.val) hh)

theorem tree_det {f : Away o → V} (h : Rooted o f) : (edgeMatrix o f).det = 1 := by
  classical
  let d (i : Away o) := Nat.find (h i.val)
  have desc {i j : Away o} (hp : f i = j.val) : d j < d i := tree_depth o h i j hp
  have diag (i : Away o) : edgeMatrix o f i i = 1 := by
    have hn : f i ≠ i.val := fun hp => (Nat.lt_irrefl _) (desc hp)
    simp [edgeMatrix,edgeRow,hn]
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm (Away o))]
  · simp [diag]
  · intro σ _ hσ
    suffices hz : (∏ i : Away o, edgeMatrix o f (σ i) i) = 0 by rw [hz,mul_zero]
    by_contra hn
    have hnz (i : Away o) : edgeMatrix o f (σ i) i ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hn) i (Finset.mem_univ i)
    have moves (i : Away o) (hm : σ i ≠ i) : d i < d (σ i) := by
      apply desc
      by_contra ne
      exact hnz i (by simp [edgeMatrix,edgeRow,hm,ne])
    have notfixed : ∃ i, σ i ≠ i := by
      by_contra! hf
      exact hσ (Equiv.ext hf)
    obtain ⟨j,hj⟩ := notfixed
    have hle (i : Away o) : d i ≤ d (σ i) := by
      by_cases hi : σ i=i
      · rw [hi]
      · exact (moves i hi).le
    have hs := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hle i)
      ⟨j,Finset.mem_univ j,moves j hj⟩
    rw [Equiv.sum_comp σ d] at hs
    exact lt_irrefl _ hs
  · simp

theorem nontree_det {f : Away o → V} (h : ¬Rooted o f) : (edgeMatrix o f).det = 0 := by
  classical
  have bad : ∃ v, ¬ Reaches o f v := Classical.not_forall.mp h
  obtain ⟨v,hv⟩ := bad
  have ho : v ≠ o := fun he => hv (he ▸ reaches_root o f)
  let y (w : V) : ℤ := if Reaches o f w then 0 else 1
  let x (i : Away o) := y i.val
  have h₀ : y o = 0 := if_pos (reaches_root o f)
  have hk : (edgeMatrix o f).mulVec x = 0 := by
    funext i
    rw [show (edgeMatrix o f).mulVec x i = y i.val - y (f i) from edge_action o f y h₀ i]
    simp [y,reaches_parent o f i]
  have he := congrArg (edgeMatrix o f).adjugate.mulVec hk
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec, Matrix.mulVec_zero] at he
  have hh := congrFun he ⟨v,ho⟩
  simpa [x,y,hv] using hh

variable {p : ℕ} [Fact p.Prime]

def parent (t : ZMod p) (s : NonRoot p → Fin 6) (i : NonRoot p) : Vertex p := six t i.val (s i)

abbrev SpanningTree (t : ZMod p) := {s : NonRoot p → Fin 6 // Rooted (origin p) (parent t s)}

private theorem one_neighbor (hp : 5 ≤ p) (t : ZMod p) (i j : NonRoot p) :
    (∑ s : Fin 6, if six t i.val s=j.val then (1:ℤ) else 0) =
      if (graph p t).Adj i.val j.val then 1 else 0 := by
  classical
  by_cases h : (graph p t).Adj i.val j.val
  · obtain ⟨s,hs⟩ := (adj_iff_six t i.val j.val).mp h
    rw [if_pos h,← hs]
    simp only [(six_injective hp t i.val).eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro s _
    exact if_neg (fun he => h ((adj_iff_six t i.val j.val).mpr ⟨s,he⟩))

theorem matrix_tree (hp : 5 ≤ p) (t : ZMod p) :
    (reducedLaplacian p t).det = (Nat.card (SpanningTree t) : ℤ) := by
  classical
  let r (i : NonRoot p) (s : Fin 6) : NonRoot p → ℤ := edgeRow (origin p) i (six t i.val s)
  have hR : reducedLaplacian p t = fun i => ∑ s, r i s := by
    ext i j
    have he : (i.val=j.val) ↔ i=j := Subtype.ext_iff.symm
    simp [r,edgeRow,reducedLaplacian,laplacian,he, Finset.sum_sub_distrib,one_neighbor hp t]
  rw [hR]
  have expand := (Matrix.detRowAlternating (n := NonRoot p) (R := ℤ)).toMultilinearMap.map_sum r
  change _ = ∑ s : NonRoot p → Fin 6, (edgeMatrix (origin p) (parent t s)).det at expand
  rw [show Matrix.det (fun i => ∑ s, r i s) =
      ∑ s : NonRoot p → Fin 6, (edgeMatrix (origin p) (parent t s)).det from expand]
  have he (s : NonRoot p → Fin 6) : (edgeMatrix (origin p) (parent t s)).det =
      if Rooted (origin p) (parent t s) then 1 else 0 := by
    split_ifs with h
    · exact tree_det _ h
    · exact nontree_det _ h
  simp_rw [he]
  simp [SpanningTree,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem tree_count_eq_critical_order (hp : 5 ≤ p) (t : ZMod p) :
    Nat.card (SpanningTree t) = Nat.card (CriticalGroup p t) := by
  rw [critical_order hp t, matrix_tree hp t]
  simp

/-- The ordinary undirected spanning subgraphs that are trees in Mathlib's sense. -/
abbrev UndirectedTrees (t : ZMod p) := {H : SimpleGraph (Vertex p) // H ≤ graph p t ∧ H.IsTree}

private def forget (t : ZMod p) (s : NonRoot p → Fin 6) : SimpleGraph (Vertex p) where
  Adj v w := (∃ i : NonRoot p, i.val=v ∧ parent t s i=w) ∨
    (∃ i : NonRoot p, i.val=w ∧ parent t s i=v)
  symm _ _ := Or.symm
  loopless v := by
    rintro (⟨i,hi,hh⟩|⟨i,hi,hh⟩) <;>
      exact ((adj_iff_six t i.val v).mpr ⟨s i,hh⟩).ne hi

private theorem forget_le (t : ZMod p) (s : NonRoot p → Fin 6) :
    forget t s ≤ graph p t := by
  rintro a b (⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩)
  · exact (adj_iff_six t _ _).mpr ⟨s i,rfl⟩
  · exact ((adj_iff_six t _ _).mpr ⟨s i,rfl⟩).symm

private theorem forget_tree (t : ZMod p) (s : SpanningTree t) : (forget t s.val).IsTree := by
  classical
  let f := parent t s.val
  let H := forget t s.val
  have step (v : Vertex p) : H.Reachable v (advance (origin p) f v) := by
    by_cases h : v = origin p
    · simpa [advance,h] using (SimpleGraph.Reachable.refl (G := H) (origin p))
    · exact (show H.Adj v (advance (origin p) f v) from Or.inl ⟨⟨v,h⟩,rfl,by simp [advance,h,f]⟩).reachable
  have walk (n : ℕ) (v : Vertex p) : H.Reachable v ((advance (origin p) f)^[n] v) := by
    induction n generalizing v with
    | zero => exact SimpleGraph.Reachable.refl v
    | succ n ih => exact (step v).trans (ih _)
  have hc : H.Connected := by
    refine H.connected_iff_exists_forall_reachable.mpr ⟨origin p,?_⟩
    intro v
    obtain ⟨n,hn⟩ := s.property v
    exact (hn ▸ walk n v).symm
  have hcard := hc.card_vert_le_card_edgeSet_add_one
  let edge (i : NonRoot p) : H.edgeSet := ⟨Sym2.mk (i.val, f i), Or.inl ⟨i,rfl,rfl⟩⟩
  have onto : Function.Surjective edge := by
    rintro ⟨z,hz⟩
    induction z using Sym2.inductionOn with
    | _ a b =>
      change H.Adj a b at hz
      rcases hz with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
      · exact ⟨i,rfl⟩
      · exact ⟨i,Subtype.ext (Sym2.eq_swap ..)⟩
  have he := Nat.card_le_card_of_surjective edge onto
  have huv : Nat.card (NonRoot p) + 1 = Nat.card (Vertex p) := by
    simpa [Nat.card_eq_fintype_card] using Fintype.card_congr (Equiv.optionSubtypeNe (origin p))
  have heq : Nat.card H.edgeSet + 1 = Nat.card (Vertex p) :=
    Nat.le_antisymm ((Nat.add_le_add_right he 1).trans huv.le) hcard
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc,heq⟩

private def eraseOrientation (t : ZMod p) (s : SpanningTree t) : UndirectedTrees t :=
  ⟨forget t s.val, forget_le t s.val, forget_tree t s⟩

private theorem erase_inj (hp : 5 ≤ p) (t : ZMod p) : Function.Injective (eraseOrientation t) := by
  classical
  intro a b hab
  have hh : forget t a.val = forget t b.val := congrArg Subtype.val hab
  apply Subtype.ext
  funext i
  apply six_injective hp t i.val
  change parent t a.val i = parent t b.val i
  let f := parent t a.val
  let g := parent t b.val
  let d (j : NonRoot p) := Nat.find (a.property j.val)
  let bad := Finset.univ.filter (fun j : NonRoot p => f j ≠ g j)
  by_contra hi
  have hi' : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image bad d ⟨i,hi'⟩
  have hne := (Finset.mem_filter.mp hm).2
  have adj : (forget t a.val).Adj m.val (g m) := hh ▸ Or.inl ⟨m,rfl,rfl⟩
  rcases adj with ⟨j,hj,hpar⟩|⟨j,hj,hpar⟩
  · exact hne ((Subtype.ext hj : j=m) ▸ hpar)
  · have hlt : d m < d j := tree_depth _ a.property j m hpar
    have hdiff : f j ≠ g j := by
      intro he
      have h₁ := tree_depth _ b.property m j hj.symm
      have h₂ := tree_depth _ b.property j m (he.symm.trans hpar)
      omega
    exact (not_lt_of_ge (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hdiff⟩))) hlt

private theorem erase_onto (t : ZMod p) : Function.Surjective (eraseOrientation t) := by
  classical
  rintro ⟨H,hle,hT⟩
  have path (v : Vertex p) : ∃ n : ℕ, ∃ w : H.Walk v (origin p), w.length = n := by
    obtain ⟨w⟩ := hT.isConnected v (origin p)
    exact ⟨w.length,w,rfl⟩
  let d (v : Vertex p) := Nat.find (path v)
  have descent (v : NonRoot p) : ∃ w, H.Adj v.val w ∧ d w < d v.val := by
    obtain ⟨w,hw⟩ := Nat.find_spec (path v.val)
    have hn := SimpleGraph.Walk.not_nil_of_ne (p := w) v.property
    refine ⟨w.snd,w.adj_snd hn,?_⟩
    have h₁ := Nat.find_min' (path w.snd) (show ∃ u : H.Walk w.snd (origin p), u.length=w.tail.length from ⟨w.tail,rfl⟩)
    have h₂ := w.length_tail_add_one hn
    dsimp [d]
    omega
  choose f hf hd using descent
  choose s hs using fun i => (adj_iff_six t i.val (f i)).mp (hle (hf i))
  have hm : parent t s = f := funext hs
  have hr : Rooted (origin p) (parent t s) := by
    rw [hm]
    intro v
    induction h : d v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v = origin p
      · subst v; exact reaches_root _ _
      · let i : NonRoot p := ⟨v,hv⟩
        exact (reaches_parent (origin p) f i).mp (ih (d (f i)) (h ▸ hd i) _ rfl)
  let a : SpanningTree t := ⟨s,hr⟩
  have hsub : forget t s ≤ H := by
    rintro v w (⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩) <;> rw [hm]
    · exact hf i
    · exact (hf i).symm
  have hcard₁ := (forget_tree t a).card_edgeFinset
  have hcard₂ := hT.card_edgeFinset
  refine ⟨a,Subtype.ext ?_⟩
  change forget t s = H
  by_contra hne
  have strict := SimpleGraph.edgeFinset_strict_mono (lt_of_le_of_ne hsub hne)
  have := Finset.card_lt_card strict
  change (forget t s).edgeFinset.card+1 = _ at hcard₁
  omega

/-- Root orientation is a bijection with ordinary undirected spanning trees. -/
noncomputable def rootedEquivUndirected (hp : 5 ≤ p) (t : ZMod p) :
    SpanningTree t ≃ UndirectedTrees t :=
  Equiv.ofBijective _ ⟨erase_inj hp t,erase_onto t⟩

theorem undirected_matrix_tree (hp : 5 ≤ p) (t : ZMod p) :
    Nat.card (UndirectedTrees t) = Nat.card (CriticalGroup p t) := by
  rw [← Nat.card_congr (rootedEquivUndirected hp t)]
  exact tree_count_eq_critical_order hp t

/-- Matrix for the action on degree-zero divisors, in the coordinates e_j−e_root. -/
def degreeZeroMatrix (t : ZMod p) : Matrix (NonRoot p) (NonRoot p) ℤ :=
  fun i j => reducedLaplacian p t i j - laplacian p t i.val (origin p)

theorem degreeZeroMatrix_apply (t : ZMod p) (v : NonRoot p → ℤ) (i : NonRoot p) :
    (degreeZeroMatrix t).mulVec v i =
      (laplacian p t).mulVec (Lattice.balance (origin p) v) i.val := by
  change (∑ j : NonRoot p, (laplacian p t i.val j.val - laplacian p t i.val (origin p))*v j) =
    ∑ j, laplacian p t i.val j * Lattice.balance (origin p) v j
  rw [Lattice.sum_at_root (origin p)]
  simp only [Lattice.balance_root, Lattice.balance_other, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_neg]
  ring

theorem row_sum_zero (hp : 5 ≤ p) (t : ZMod p) (i : Vertex p) :
    (∑ v, laplacian p t i v) = 0 := by
  have h := lapValue_eq hp t (fun _ => (1:ℤ)) i
  simpa [Matrix.mulVec,dotProduct,lapValue] using h

private theorem det_identity_add_ones (α : Type*) [Fintype α] [DecidableEq α] :
    (1 + (Matrix.of fun (_ _ : α) => (1 : ℤ))).det = 1 + (Fintype.card α : ℤ) := by
  let U : Matrix α Unit ℤ := fun _ _ => 1
  let W : Matrix Unit α ℤ := fun _ _ => 1
  let M := Matrix.fromBlocks (1 : Matrix α α ℤ) U (-W) (1 : Matrix Unit Unit ℤ)
  let T := Matrix.fromBlocks (1 : Matrix α α ℤ) (0 : Matrix α Unit ℤ) W (1 : Matrix Unit Unit ℤ)
  have h₁ : M*T = Matrix.fromBlocks (1+U*W) U 0 1 := by
    simp [M,T,Matrix.fromBlocks_multiply]
  have h₂ : T*M = Matrix.fromBlocks 1 U 0 (W*U+1) := by
    simp [M,T,Matrix.fromBlocks_multiply]
  have hh : (M*T).det = (T*M).det := by rw [Matrix.det_mul,Matrix.det_mul,mul_comm]
  rw [h₁,h₂, Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, mul_one, one_mul, Matrix.det_unique (W*U+1)] at hh
  have hw : U*W = (Matrix.of fun (_ _ : α) => (1 : ℤ)) := by ext; simp [Matrix.mul_apply, U,W]
  rw [hw] at hh
  simpa [Matrix.mul_apply,U,W,add_comm] using hh

theorem degreeZeroMatrix_factor (hp : 5 ≤ p) (t : ZMod p) :
    degreeZeroMatrix t = reducedLaplacian p t * (1 + (Matrix.of fun (_ _ : NonRoot p) => (1 : ℤ))) := by
  rw [Matrix.mul_add,Matrix.mul_one]
  ext i j
  have h := row_sum_zero hp t i.val
  rw [Lattice.sum_at_root (origin p)] at h
  change laplacian p t i.val (origin p) + (∑ k : NonRoot p, laplacian p t i.val k.val) = 0 at h
  change laplacian p t i.val j.val - laplacian p t i.val (origin p) =
    laplacian p t i.val j.val + ∑ k : NonRoot p, laplacian p t i.val k.val * 1
  simp only [mul_one]
  omega

/-- The determinant on the degree-zero lattice carries the extra factor |V|=p³. -/
theorem degree_zero_tree_product (hp : 5 ≤ p) (t : ZMod p) :
    (degreeZeroMatrix t).det = (p:ℤ)^3 * Nat.card (SpanningTree t) := by
  have h := Fintype.card_congr (Equiv.optionSubtypeNe (origin p))
  have hdim : Fintype.card (NonRoot p) + 1 = p^3 := by
    simpa [Fintype.card_option, Vertex, pow_succ, mul_assoc] using h
  have hd : (Fintype.card (NonRoot p) : ℤ) + 1 = (p:ℤ)^3 := by exact_mod_cast hdim
  rw [degreeZeroMatrix_factor hp t, Matrix.det_mul, det_identity_add_ones, matrix_tree hp t]
  rw [add_comm (1:ℤ), hd, mul_comm]

end Heisenberg.Kirchhoff
