import Heisenberg.InversePairing
import Heisenberg.Kirchhoff
import Heisenberg.AbelianValuation
import Heisenberg.Abelian

namespace Heisenberg.TreeProduct

open Fourier InversePairing

set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharZero k]

noncomputable def pointwise {ι M : Type*} [AddCommGroup M] [Module k M]
    (f : ι → Module.End k M) : Module.End k (ι → M) :=
  LinearMap.pi fun i => (f i).comp (LinearMap.proj i)

theorem pointwise_det {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module k M]
    [Module.Free k M] [Module.Finite k M] (f : ι → Module.End k M) :
    (pointwise f).det = ∏ i, (f i).det := LinearMap.det_pi f

private theorem det_intertwine {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module k A]
    [Module k B] (e : A ≃ₗ[k] B) (a : Module.End k A) (b : Module.End k B)
    (h : ∀ x, b (e x) = e (a x)) : b.det = a.det := by
  have he : b = e.toLinearMap.comp (a.comp e.symm.toLinearMap) := by
    ext x
    simpa using h (e.symm x)
  rw [he]
  exact LinearMap.det_conj a e

private def expandLin (ψ : AddChar (ZMod p) k) :
    (ZMod p → ZMod p → ZMod p → k) →ₗ[k] (Vertex p → k) where
  toFun := expand ψ
  map_add' a b := by ext ⟨x,y,z⟩; simp [expand,wave,mul_add,Finset.sum_add_distrib]
  map_smul' c a := by ext ⟨x,y,z⟩; simp [expand,wave,Finset.mul_sum,mul_left_comm]

private def avg (f : Vertex p → k) : k := (∑ v, f v) / (p:k)^3

private theorem modulus_ne : (p:k) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private theorem avg_add (f g : Vertex p → k) : avg (f+g) = avg f + avg g := by
  simp [avg,Finset.sum_add_distrib,add_div]

private theorem avg_smul (a : k) (g : Vertex p → k) : avg (a • g) = a * avg g := by
  simp [avg,← Finset.mul_sum,mul_div_assoc]

private def regular (t : ZMod p) : Module.End k (Vertex p → k) where
  toFun g := (scalarLap t).mulVec g + fun _ => avg g
  map_add' f g := by ext v; simp [Matrix.mulVec_add,avg_add]; ring
  map_smul' c f := by ext v; simp [Matrix.mulVec_smul,avg_smul,mul_add]

private def balancing (f : NonRoot p → k) (v : Vertex p) : k :=
  if h : v = origin p then -∑ i, f i else f ⟨v,h⟩

private def decomp : k × (NonRoot p → k) →ₗ[k] (Vertex p → k) where
  toFun q := fun v => q.1 + balancing q.2 v
  map_add' a b := by ext v; by_cases h : v=origin p <;>
    simp [balancing,h,Finset.sum_add_distrib] <;> ring
  map_smul' c a := by ext v; by_cases h : v=origin p <;>
    simp [balancing,h,← Finset.mul_sum,mul_add]

private theorem avg_decomp (q : k × (NonRoot p → k)) : avg (decomp q) = q.1 := by
  have hsize : (Fintype.card (Vertex p) : k) = (p:k)^3 := by
    simp [Vertex,pow_succ,mul_assoc]
  have other (i : NonRoot p) : balancing q.2 i.val = q.2 i := dif_neg i.property
  have hz : (∑ v, balancing q.2 v) = 0 := by
    rw [← (Equiv.optionSubtypeNe (origin p)).sum_comp,Fintype.sum_option]
    simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,other]
    simp [balancing]
  change (∑ v : Vertex p, (q.1+balancing q.2 v)) / _ = _
  rw [Finset.sum_add_distrib,hz,add_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hsize]
  field_simp [modulus_ne (p:=p) (k:=k)]

private theorem decomp_bijective : Function.Bijective (decomp (p:=p) (k:=k)) := by
  have h₁ : Function.Injective (decomp (p:=p) (k:=k)) := by
    intro a b e
    have h : a.1=b.1 := by simpa only [avg_decomp] using congrArg avg e
    apply Prod.ext h
    ext i
    have hh := congrFun e i.val
    simpa [decomp,balancing,i.property,h] using hh
  refine ⟨h₁,?_⟩
  intro f
  let q : k × (NonRoot p → k) := (avg f, fun i => f i.val - avg f)
  refine ⟨q,?_⟩
  have he (i : NonRoot p) : decomp q i.val = f i.val := by
    simp [decomp,q,balancing,i.property]
  have hs : (∑ v, decomp q v) = ∑ v, f v := by
    have h : avg (decomp q) = avg f := avg_decomp q
    exact (div_left_inj' (pow_ne_zero _ (modulus_ne (p:=p) (k:=k)))).mp h
  rw [← (Equiv.optionSubtypeNe (origin p)).sum_comp, Fintype.sum_option,
    ← (Equiv.optionSubtypeNe (origin p)).sum_comp f, Fintype.sum_option] at hs
  simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,he] at hs
  funext v
  by_cases h : v=origin p
  · subst v; exact add_right_cancel hs
  · exact he ⟨v,h⟩

private def reducedAct (t : ZMod p) : Module.End k (NonRoot p → k) :=
  ((Kirchhoff.degreeZeroMatrix t).map (Int.castRingHom k)).mulVecLin

private theorem balancing_action (t : ZMod p) (f : NonRoot p → k) (i : NonRoot p) :
    (scalarLap t).mulVec (balancing f) i.val = reducedAct t f i := by
  change (∑ v, scalarLap t i.val v * balancing f v) =
    ∑ j : NonRoot p, ((Kirchhoff.degreeZeroMatrix t i j : ℤ):k)* f j
  rw [← (Equiv.optionSubtypeNe (origin p)).sum_comp,Fintype.sum_option]
  simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,
    show ∀ j : NonRoot p, balancing f j.val = f j from fun j => dif_neg j.property]
  simp [balancing,Kirchhoff.degreeZeroMatrix,reducedLaplacian,scalarLap,sub_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem regular_tree_product (hp : 5 ≤ p) (t : ZMod p) :
    (regular (k:=k) t).det = (p:k)^3 * (Nat.card (Kirchhoff.SpanningTree t):k) := by
  let e := LinearEquiv.ofBijective (decomp (p:=p) (k:=k)) decomp_bijective
  have c (a : k) : (scalarLap t).mulVec (fun _ => a) = 0 := by
    funext v; simp [scalarLap_apply hp,nsmul_eq_mul]
  have hd := det_intertwine e ((LinearMap.id (R:=k) (M:=k)).prodMap (reducedAct t)) (regular t) (by
    intro q
    apply e.symm.injective
    apply e.injective
    simp only [LinearEquiv.apply_symm_apply]
    have pos (i : NonRoot p) : regular t (e q) i.val = e ((LinearMap.id.prodMap (reducedAct t)) q) i.val := by
      have hv : e q = (fun _ => q.1) + balancing q.2 := rfl
      change (scalarLap t).mulVec (e q) i.val + avg (decomp q) = q.1 + balancing (reducedAct t q.2) i.val
      rw [hv,Matrix.mulVec_add,c,zero_add,balancing_action,avg_decomp]
      simp [balancing,i.property,add_comm]
    have hsum : (∑ v, regular t (e q) v) = ∑ v, e ((LinearMap.id.prodMap (reducedAct t)) q) v := by
      apply (div_left_inj' (pow_ne_zero 3 (modulus_ne (p:=p) (k:=k)))).mp
      change avg (regular t (e q)) = avg (decomp _)
      rw [avg_decomp]
      change avg ((scalarLap t).mulVec (e q) + (fun _ => avg (decomp q))) = q.1
      rw [avg_add,avg_decomp]
      simp [avg, sum_lap hp,Vertex,pow_succ,modulus_ne,mul_assoc]
      field_simp [modulus_ne (p:=p) (k:=k)]
      <;> ring
    rw [← (Equiv.optionSubtypeNe (origin p)).sum_comp, Fintype.sum_option,
      ← (Equiv.optionSubtypeNe (origin p)).sum_comp (e _), Fintype.sum_option] at hsum
    simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,pos] at hsum
    funext v
    by_cases h : v=origin p
    · subst v; exact add_right_cancel hsum
    · exact pos ⟨v,h⟩)
  rw [hd,LinearMap.det_prodMap,LinearMap.det_id,one_mul]
  have he := congrArg (Int.castRingHom k) (Kirchhoff.degree_zero_tree_product hp t)
  change (Matrix.toLin' ((Int.castRingHom k).mapMatrix (Kirchhoff.degreeZeroMatrix t))).det = _
  rw [LinearMap.det_toLin', ← RingHom.map_det]
  simpa using he

private def lineMean (a : ZMod p → k) : k := (∑ x, a x)/(p:k)

def correctedBlock (t : ZMod p) (ψ : AddChar (ZMod p) k) (u s : ZMod p) :
    Module.End k (ZMod p → k) where
  toFun a := blockLin t (dilate ψ u) (dilate ψ s) a +
    (fun _ => if u=0 ∧ s=0 then lineMean a else 0)
  map_add' a b := by
    ext x; by_cases h : u=0 ∧ s=0 <;> simp [h,lineMean,Finset.sum_add_distrib,add_div] <;> ring
  map_smul' c a := by
    ext x; by_cases h : u=0 ∧ s=0 <;> simp [h,lineMean,← Finset.mul_sum,mul_div_assoc,mul_add]

private theorem sum_synth (ψ : AddChar (ZMod p) k) (hψ : ψ≠0) (a : ZMod p → k) :
    ∑ x, synth ψ a x = (p:k)*a 0 := by
  simpa [synth,LinearMap.coe_mk,AddHom.coe_mk] using synth_twice ψ hψ a 0

private theorem avg_expand (ψ : AddChar (ZMod p) k) (hψ : ψ≠0) (a : ZMod p → ZMod p → ZMod p → k) :
    avg (expand ψ a) = lineMean (a 0 0) := by
  have h (x : ZMod p) : (∑ y, ∑ z, expand ψ a (x,y,z)) = (p:k)^2*a 0 0 x := by
    change (∑ y, project (expand ψ a) x y) = _
    simp_rw [project_expand ψ hψ, ← Finset.mul_sum,sum_synth ψ hψ]
    ring
  simp [avg,lineMean,Fintype.sum_prod_type,h,← Finset.mul_sum]
  field_simp [modulus_ne (p:=p) (k:=k)]
  <;> ring

private theorem blocks_regular (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) k) (hψ : ψ≠0)
    (a : ZMod p → ZMod p → ZMod p → k) :
    regular t (expand ψ a) = expand ψ (fun u s => correctedBlock t ψ u s (a u s)) := by
  let q := fun u s (x : ZMod p) => if u=0 ∧ s=0 then lineMean (a u s) else 0
  let b := fun u s => block t (dilate ψ u) (dilate ψ s) (a u s)
  have hd : (fun u s => correctedBlock t ψ u s (a u s)) = b+q := rfl
  have hq (x y z : ZMod p) : expand ψ q (x,y,z) = lineMean (a 0 0) := by
    simp [q,expand,wave,dilate,mul_ite,Finset.sum_ite_eq,ite_and]
  rw [hd,show expand ψ (b+q) = expand ψ b+expand ψ q from (expandLin ψ).map_add ..]
  funext ⟨x,y,z⟩
  change (scalarLap t).mulVec (expand ψ a) _ + avg (expand ψ a) = expand ψ b _ + expand ψ q _
  rw [expand_blocks hp,avg_expand ψ hψ,hq]

theorem all_blocks (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) k) (hψ : ψ≠0) :
    (regular t).det = ∏ u, ∏ s, (correctedBlock t ψ u s).det := by
  let e := LinearEquiv.ofBijective (expandLin ψ) (expand_bijective ψ hψ)
  rw [det_intertwine e (pointwise (fun u => pointwise (correctedBlock t ψ u))) (regular t)
    (blocks_regular hp t ψ hψ),pointwise_det]
  simp_rw [pointwise_det]

private def shift (r : ZMod p) : (ZMod p → k) ≃ₗ[k] (ZMod p → k) where
  toFun a := fun x => a (x+r)
  invFun a := fun x => a (x-r)
  left_inv a := by ext x; simp
  right_inv a := by ext x; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem nonlinear_block_det (t : ZMod p) (ψ : AddChar (ZMod p) k) (u s : ZMod p) (hs : s ≠ 0) :
    (correctedBlock t ψ u s).det = (blockLin t 0 (dilate ψ s)).det := by
  let r := u/s
  have hc : dilate (dilate ψ s) r = dilate ψ u := by
    ext x
    have he : s*(u/s)=u := by field_simp
    simp [dilate,r,← mul_assoc,he]
  apply det_intertwine (shift r)
  intro a
  ext x
  change block t (dilate ψ u) (dilate ψ s) (fun z => a (z+r)) x +
    (if u=0 ∧ s=0 then _ else 0) = block t 0 (dilate ψ s) a (x+r)
  rw [← hc, if_neg (fun h => hs h.2), add_zero]
  exact block_shift t r (dilate ψ s) a x

theorem block_det (t : ZMod p) (ψ : AddChar (ZMod p) k) (u s : ZMod p) (hs : s ≠ 0) :
    (blockLin t (dilate ψ u) (dilate ψ s)).det = (blockLin t 0 (dilate ψ s)).det := by
  have he : correctedBlock t ψ u s = blockLin t (dilate ψ u) (dilate ψ s) := by
    apply LinearMap.ext
    intro a
    funext x
    change block t (dilate ψ u) (dilate ψ s) a x +
      (if u=0 ∧ s=0 then _ else 0) = block t (dilate ψ u) (dilate ψ s) a x
    rw [if_neg (fun h => hs h.2), add_zero]
  rw [← he, nonlinear_block_det t ψ u s hs]

/-- The trivial abelian mode is replaced by 1 when regularizing the graph Laplacian. -/
def abelianFactor (ψ : AddChar (ZMod p) k) (u a : ZMod p) : k :=
  if u=0 ∧ a=0 then 1 else -AbelianValuation.eigenvalue (ψ 1) a u

private theorem abelian_wave (t u a : ZMod p) (ψ : AddChar (ZMod p) k) (x : ZMod p) :
    block t (dilate ψ u) (dilate ψ 0) (fun z => ψ (a*z)) x =
      -AbelianValuation.eigenvalue (ψ 1) a u * ψ (a*x) := by
  have powChar (z : ZMod p) : ψ 1 ^ z.val = ψ z := by
    rw [← ψ.map_nsmul_eq_pow]; simp [nsmul_eq_mul]
  simp [block,dilate,AbelianValuation.eigenvalue,AbelianValuation.directions,
    powChar,Fin.sum_univ_succ,sub_eq_add_neg,mul_add,AddChar.map_add_eq_mul]
  ring

private theorem abelian_block_det (t u : ZMod p) (ψ : AddChar (ZMod p) k) (hψ : ψ≠0) :
    (correctedBlock t ψ u 0).det = ∏ a, abelianFactor ψ u a := by
  let e := LinearEquiv.ofBijective (synth ψ) (synth_bijective ψ hψ)
  let f := pointwise (fun a => LinearMap.mulLeft k (abelianFactor ψ u a))
  have inter (b : ZMod p → k) : correctedBlock t ψ u 0 (e b) = e (f b) := by
    have he : e b = ∑ a, b a • (fun z => ψ (a*z)) := by
      ext x; simp [e,synth,mul_comm]
    have act (a : ZMod p) :
        correctedBlock t ψ u 0 (fun z => ψ (a*z)) =
          fun x => abelianFactor ψ u a * ψ (a*x) := by
      ext x
      change block t (dilate ψ u) (dilate ψ 0) (fun z => ψ (a*z)) x +
        (if u=0 ∧ (0:ZMod p)=0 then lineMean (fun z => ψ (a*z)) else 0) = _
      rw [abelian_wave]
      by_cases hu : u=0 <;> by_cases ha : a=0
      · subst u; subst a
        simp [abelianFactor,AbelianValuation.eigenvalue,AbelianValuation.directions,
          Fin.sum_univ_succ,lineMean,modulus_ne (p:=p) (k:=k)]
        norm_num
      · simp [hu,ha,abelianFactor,lineMean,orthogonality ψ hψ]
      · simp [hu,ha,abelianFactor]
      · simp [hu,ha,abelianFactor]
    rw [he,map_sum]
    simp_rw [map_smul,act]
    ext x
    simp [e,synth,f,pointwise,LinearMap.mulLeft,Finset.sum_apply,mul_assoc,mul_comm,mul_left_comm]
  rw [det_intertwine e f _ inter,show f.det = _ from pointwise_det _]
  simp

/-- Each nonlinear central character contributes the determinant of its single
Schrödinger block with multiplicity p. The deleted constant eigenvalue is
excluded from the abelian character product. -/
theorem tree_product (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) k) (hψ : ψ≠0) :
    (p:k)^3 * (Nat.card (Kirchhoff.SpanningTree t):k) =
      (∏ q : {q : ZMod p × ZMod p // q ≠ (0,0)},
        -AbelianValuation.eigenvalue (ψ 1) q.val.1 q.val.2) *
      (∏ s : {s : ZMod p // s≠0}, (blockLin t 0 (dilate ψ s.val)).det ^ p) := by
  classical
  have per (u : ZMod p) : (∏ s, (correctedBlock t ψ u s).det) =
      (∏ a, abelianFactor ψ u a) *
      (∏ s : {s : ZMod p // s≠0}, (blockLin t 0 (dilate ψ s.val)).det) := by
    rw [←(Equiv.optionSubtypeNe (0:ZMod p)).prod_comp,Fintype.prod_option]
    simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,
      abelian_block_det t u ψ hψ]
    congr 1
    apply Finset.prod_congr rfl
    intro s _
    exact nonlinear_block_det t ψ u s.val s.property
  have ab : (∏ u, ∏ a, abelianFactor ψ u a) =
      ∏ q : {q : ZMod p × ZMod p // q≠(0,0)}, -AbelianValuation.eigenvalue (ψ 1) q.val.1 q.val.2 := by
    rw [Finset.prod_comm]
    let f := fun q : ZMod p × ZMod p => abelianFactor ψ q.2 q.1
    change (∏ a, ∏ u, f (a,u)) = _
    rw [← Fintype.prod_prod_type,←(Equiv.optionSubtypeNe ((0,0):ZMod p × ZMod p)).prod_comp f,
      Fintype.prod_option]
    simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some]
    rw [show f (0,0)=1 by simp [f,abelianFactor],one_mul]
    apply Finset.prod_congr rfl
    intro q _
    exact if_neg (fun hu => q.property (Prod.ext hu.2 hu.1))
  rw [← regular_tree_product hp t, all_blocks hp t ψ hψ]
  simp_rw [per]
  rw [Finset.prod_mul_distrib,ab,Finset.prod_const,Finset.card_univ,ZMod.card,Finset.prod_pow]

/-- Product formula for ordinary undirected spanning trees of the original graph. -/
theorem undirected_tree_product (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) k) (hψ : ψ≠0) :
    (p:k)^3 * (Nat.card (Kirchhoff.UndirectedTrees t):k) =
      (∏ q : {q : ZMod p × ZMod p // q ≠ (0,0)},
        -AbelianValuation.eigenvalue (ψ 1) q.val.1 q.val.2) *
      (∏ s : {s : ZMod p // s≠0}, (blockLin t 0 (dilate ψ s.val)).det ^ p) := by
  rw [← Nat.card_congr (Kirchhoff.rootedEquivUndirected hp t)]
  exact tree_product hp t ψ hψ

/-- Integral matrix of a central block, written in the standard coordinate basis. -/
def centralMatrix {D : Type*} [CommRing D] (ζ : D) (t s : ZMod p) :
    Matrix (ZMod p) (ZMod p) D := fun x y =>
  (if y=x then 6 - ζ^(s*x).val - ζ^(s*(-x)).val else 0) -
  (if y=x+1 then 1 + ζ^(s*(x+t)).val else 0) -
  (if y=x-1 then 1 + ζ^(s*(-x+1-t)).val else 0)

theorem centralMatrix_action (ψ : AddChar (ZMod p) k) (t s : ZMod p) :
    (centralMatrix (ψ 1) t s).mulVecLin = blockLin t 0 (dilate ψ s) := by
  have powChar (z : ZMod p) : ψ 1 ^ z.val = ψ z := by
    rw [← ψ.map_nsmul_eq_pow]; simp [nsmul_eq_mul]
  ext f x
  simp [centralMatrix,Matrix.mulVec,dotProduct,Finset.sum_sub_distrib,sub_mul,ite_mul,
    blockLin,block,dilate,powChar]

theorem map_centralMatrix {D : Type*} [CommRing D] (ι : D →+* k) (ζ : D) (t s : ZMod p) :
    ι.mapMatrix (centralMatrix ζ t s) = centralMatrix (ι ζ) t s := by
  ext i j
  change ι (centralMatrix ζ t s i j) = _
  unfold centralMatrix
  split_ifs <;> simp [map_ofNat]

/-- The product identity holds in any integral coefficient ring embedded in a
characteristic-zero splitting field. This transfers the graph identity to the
integral order, before taking a uniformizer valuation. -/
theorem integral_tree_product {D : Type*} [CommRing D] (ι : D →+* k) (hi : Function.Injective ι)
    (hp : 5 ≤ p) (ζ : D) (hz : ζ^p=1) (hne : ζ≠1) (t : ZMod p) :
    (p:D)^3 * (Nat.card (Kirchhoff.UndirectedTrees t):D) =
      (∏ q : {q : ZMod p × ZMod p // q ≠ (0,0)},
        -AbelianValuation.eigenvalue ζ q.val.1 q.val.2) *
      (∏ s : {s : ZMod p // s≠0}, (centralMatrix ζ t s.val).det ^ p) := by
  have hζ : (ι ζ)^p=1 := by rw [←map_pow,hz,map_one]
  let ψ := rootChar (ι ζ) hζ
  have hψ : ψ≠0 := rootChar_nonzero hζ (fun h => hne (hi (by simpa using h)))
  have hψ1 : ψ 1 = ι ζ := by
    change (ι ζ)^(1:ZMod p).val = _
    rw [ZMod.val_one'' (Fact.out : p.Prime).ne_one,pow_one]
  have he (a b : ZMod p) : ι (AbelianValuation.eigenvalue ζ a b) =
      AbelianValuation.eigenvalue (ψ 1) a b := by
    simp [AbelianValuation.eigenvalue,hψ1,map_ofNat]
  have hm (s : ZMod p) : ι (centralMatrix ζ t s).det = (blockLin t 0 (dilate ψ s)).det := by
    rw [RingHom.map_det,map_centralMatrix,← hψ1,← centralMatrix_action]
    exact (LinearMap.det_toLin' _).symm
  apply hi
  simpa only [map_mul,map_pow,map_natCast,map_prod,map_neg,he,hm] using undirected_tree_product hp t ψ hψ

/-- Sum of the exact orders of all nontrivial abelian factors in the product,
with the two isotropic lines contributing four additional powers apiece per vector. -/
theorem abelian_total_order (hp : 5 ≤ p) :
    (∑ q : {q : ZMod p × ZMod p // q ≠ (0,0)}, if AbelianValuation.Q q.val.1 q.val.2=0 then 6 else 2) =
      (p-1)*(2*p + topMultiplicity p) := by
  classical
  let w (u v : ZMod p) := if AbelianValuation.Q u v=0 then 6 else 2
  let n := if p%3=1 then 2 else 0
  have row₀ : (∑ u, w u 0) = 2*p+4 := by
    have ev (u : ZMod p) : w u 0 = 2 + if u=0 then 4 else 0 := by
      by_cases h : u=0 <;> simp [w,AbelianValuation.Q,h]
    simp [ev, Finset.sum_add_distrib,mul_comm]
  have row (v : ZMod p) (hv : v≠0) : (∑ u, w u v) = 2*p+4*n := by
    rw [←Equiv.sum_comp (Equiv.mulRight₀ v hv) (fun u => w u v)]
    have ev (a : ZMod p) : w (a*v) v = 2 + 4*(if Isotropic a then 1 else 0) := by
      have norm : AbelianValuation.Q (a*v) v = (a^2+a+1)*v^2 := by unfold AbelianValuation.Q; ring
      by_cases h : Isotropic a
      · simp [w,norm,show a^2+a+1=0 from h,h]
      · simp [w,norm,show a^2+a+1≠0 from h,h,hv]
    change (∑ a, w (a*v) v) = _
    simp_rw [ev]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,isotropic_count hp]
    simp [n,mul_comm]
  have nc : Fintype.card {v : ZMod p // v≠0} = p-1 := by
    simp [Fintype.card_subtype_compl]
  let f := fun q : ZMod p × ZMod p => w q.1 q.2
  have all : (∑ q, f q) = (2*p+4) + (p-1)*(2*p+4*n) := by
    rw [Fintype.sum_prod_type]
    change (∑ u : ZMod p, ∑ v : ZMod p, w u v) = _
    rw [Finset.sum_comm,
      ← (Equiv.optionSubtypeNe (0:ZMod p)).sum_comp (fun v => ∑ u, w u v),Fintype.sum_option]
    simp only [f,Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,row₀]
    simp_rw [show ∀ v : {v : ZMod p // v≠0}, (∑ u, w u v.val) = 2*p+4*n from fun v => row v.val v.property]
    simp [nc]
  rw [←(Equiv.optionSubtypeNe ((0,0):ZMod p × ZMod p)).sum_comp f,Fintype.sum_option] at all
  simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some] at all
  have originWeight : f (0,0) = 6 := by simp [f,w,AbelianValuation.Q]
  rw [originWeight] at all
  change (∑ q : {q : ZMod p × ZMod p // q≠(0,0)}, f q.val) = _
  have hmod : p%3≠0 := by
    intro h
    have hd := (Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have cases : p%3=1 ∨ p%3=2 := by omega
  have hm : p-1+1 = p := by omega
  rcases cases with h|h <;> simp [n,h,topMultiplicity] at all ⊢ <;> nlinarith

end Heisenberg.TreeProduct
