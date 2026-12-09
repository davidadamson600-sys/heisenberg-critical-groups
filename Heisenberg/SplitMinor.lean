import Heisenberg.SplitBoundary

namespace Heisenberg.CentralRank

open Symbol LadderPairing

variable {p : ℕ} [Fact p.Prime] {O V : Type*} [CommRing O]
  [AddCommGroup V] [Module (ZMod p) V]
  {ψ : AddChar (ZMod p) O} {t : ZMod p} {F : Form (ZMod p) V}
  {k : Type*} [Field k] [Algebra (ZMod p) k] {D : Realization ψ t F} {l n : ℕ}

namespace SplitBoundary

/-- Keep the initial symbol and the coordinates of a rank factorization
together. Both transform by the same linear combination. -/
def paired (B : SplitBoundary D l k) (i : ℕ) (f : BlockOp p O → Fin n → k) :
    Submodule k (BlockOp p k × (Fin n → k)) :=
  Submodule.span k {z | ∃ u, W ψ i u ∧ (B.initial i u, f u) = z}

theorem realize (B : SplitBoundary D l k) {i : ℕ} {X : BlockOp p k}
    (hx : X ∈ B.available i) (f : BlockOp p O → Fin n → k) :
    ∃ y, (X,y) ∈ B.paired i f := by
  unfold available at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,hu,rfl⟩ := hx
    exact ⟨f u,Submodule.subset_span ⟨u,hu,rfl⟩⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add _ _ _ _ a b =>
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    exact ⟨x+y,Submodule.add_mem _ hx hy⟩
  | smul r _ _ a =>
    obtain ⟨x,hx⟩ := a
    exact ⟨r • x,Submodule.smul_mem _ r hx⟩

/-- The pairing rule on words extends to all simultaneous combinations. This
step uses bilinearity in the splitting field, not any coefficient lifts. -/
theorem extend_rule (B : SplitBoundary D l k) (C R : V → Fin n → k)
    (hf : ∀ u v, C u ⬝ᵥ R v = algebraMap (ZMod p) k (F u v))
    {i j : ℕ} {x y : BlockOp p k × (Fin n → k)}
    (hx : x ∈ B.paired i (C ∘ D.q)) (hy : y ∈ B.paired j (R ∘ B.qrow))
    (hij : 2*l ≤ i+j) :
    x.2 ⬝ᵥ y.2 = (if i+j=2*l then B.γ else 0) *
      Matrix.trace (LinearMap.toMatrix' (y.1 * x.1 * B.E)) := by
  unfold paired at hx hy
  induction hx,hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    simp only [Function.comp_apply,hf]
    rcases eq_or_lt_of_le hij with h|h
    · rw [if_pos h.symm]
      exact B.trace hu hv h.symm
    · rw [if_neg (ne_of_gt h),zero_mul,B.vanish hu hv h,map_zero]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ a b =>
    simp only [Prod.snd_add,Prod.fst_add,add_dotProduct,mul_add,add_mul,map_add,Matrix.trace_add,a,b]
  | add_right _ _ _ _ _ _ a b =>
    simp only [Prod.snd_add,Prod.fst_add,dotProduct_add,mul_add,add_mul,map_add,Matrix.trace_add,a,b]
  | smul_left r _ _ _ _ a =>
    simp only [Prod.smul_snd,Prod.smul_fst,smul_dotProduct,mul_smul_comm,smul_mul_assoc,map_smul,
      Matrix.trace_smul,a,smul_eq_mul]
    ring
  | smul_right r _ _ _ _ a =>
    simp only [Prod.smul_snd,Prod.smul_fst,dotProduct_smul,smul_mul_assoc,map_smul,
      Matrix.trace_smul,a,smul_eq_mul]
    ring

end SplitBoundary

/-- A full weighted minor can be constructed over k even when no splitting
scalar has an integral lift. Its factorization still has the original
prime-field rank as inner dimension. -/
theorem split_rank_lower [FiniteDimensional (ZMod p) V] (B : SplitBoundary D l k)
    (hp : 5≤p) (hl : l≤(p-1)/2) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1) :
    (l+1)^2 ≤ Module.finrank (ZMod p) (LinearMap.range F) := by
  let N := Module.finrank (ZMod p) (LinearMap.range F)
  obtain ⟨C,R,hf⟩ := split_factorization k F
  let e := (stateBasis hp ω κ hω hnorm).equivFun
  have col (j : Labels l) : ∃ z : BlockOp p k × (Fin N → k),
      z ∈ B.paired (weight j) (C ∘ D.q) ∧ e.conjRingEquiv z.1 = act κ (offset j) := by
    obtain ⟨X,hX,h⟩ := B.polar_word hp ω κ hω hnorm (weight j) (offset j)
      (by unfold offset weight; omega) (by unfold offset weight; omega)
    obtain ⟨y,hy⟩ := B.realize hX (C ∘ D.q)
    exact ⟨(X,y),hy,h⟩
  have row (i : Labels l) : ∃ z : BlockOp p k × (Fin N → k),
      z ∈ B.paired (2*l-weight i) (R ∘ B.qrow) ∧ e.conjRingEquiv z.1 = act κ (-offset i) := by
    have hi := i.1.isLt
    have hj := i.2.isLt
    obtain ⟨X,hX,h⟩ := B.polar_word hp ω κ hω hnorm (2*l-weight i) (-offset i)
      (by unfold offset weight; omega) (by unfold offset weight; omega)
    obtain ⟨y,hy⟩ := B.realize hX (R ∘ B.qrow)
    exact ⟨(X,y),hy,h⟩
  choose c hc hc' using col
  choose r hr hr' using row
  let A : Matrix (Fin N) (Labels l) k := fun a j => (c j).2 a
  let M : Matrix (Labels l) (Fin N) k := fun i a => (r i).2 a
  have he : M*A = minor (p:=p) κ B.γ (M*A) := by
    ext i j
    have hi := i.1.isLt
    have hj := i.2.isLt
    have hb : weight i ≤ 2*l := by unfold weight; omega
    have hdot : (M*A) i j = (c j).2 ⬝ᵥ (r i).2 := dotProduct_comm _ _
    rw [minor]
    by_cases hlt : weight i < weight j
    · rw [if_pos hlt,hdot,B.extend_rule C R hf (hc j) (hr i) (by omega),if_neg (by omega),zero_mul]
    rw [if_neg hlt]
    by_cases heq : weight i=weight j
    · rw [if_pos heq,hdot,B.extend_rule C R hf (hc j) (hr i) (by omega),if_pos (by omega)]
      have hE : e.conjRingEquiv B.E=projector :=
        initial_projector_of B.E B.T B.eig B.complement hp ω κ hω hnorm
      rw [←trace_conjugate e,map_mul e.conjRingEquiv,map_mul e.conjRingEquiv,hr',hc',hE,trace_entry]
    · rw [if_neg heq]
  have hκ : κ≠0 := by rintro rfl; simp at hnorm
  have hi : Function.Injective (M*A).mulVecLin := by
    rw [he]
    exact minor_injective hp hl κ B.γ hκ B.nonzero _
  have hi' : Function.Injective A.mulVecLin := by
    rw [Matrix.mulVecLin_mul] at hi
    exact fun x y hxy => hi (congrArg M.mulVecLin hxy)
  simpa only [Module.finrank_fintype_fun_eq_card,Labels,Fintype.card_prod,Fintype.card_fin,pow_two,N]
    using LinearMap.finrank_le_finrank_of_injective hi'

/-- The full central rank over the prime field, including the nonsplit case.
The upper filtration is only used over the original integral coefficient ring. -/
theorem split_central_rank [FiniteDimensional (ZMod p) V] (B : SplitBoundary D (depth t-2) k)
    (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1)
    (hF : ∀ u v, F u v=F v u) :
    Module.finrank (ZMod p) (LinearMap.range F)=(depth t-1)^2 := by
  have hd : 2 ≤ depth t := by unfold depth; split_ifs <;> decide
  rw [show depth t-1=depth t-2+1 by omega]
  apply le_antisymm
  · apply rank_upper D hF
    intro u v hu hv
    obtain ⟨w,hw,he⟩ := B.row_cover hv
    rw [←he]
    exact B.vanish hu hw (by omega)
  · exact split_rank_lower B hp (ladder_in_range hp t) ω κ hω hnorm

end Heisenberg.CentralRank
