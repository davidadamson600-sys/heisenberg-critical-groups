import Heisenberg.GraphRows
import Heisenberg.AbelianGraphLift
import Heisenberg.AbelianPerfect

namespace Heisenberg.GraphRows

open Matrix GreenLayer IntegralLayers GraphPairings AbelianPairing GraphPresentation Lattice
open scoped Heisenberg.AbelianPairing
noncomputable section

variable {p : ℕ} [hp' : Fact p.Prime] {d : ℕ}
  {K : Type*} [Field K] [CharZero K] {t : ZMod p}
  {B : Matrix (NonRoot p) (NonRoot p) ℤ}

/-- A central difference, in the actual pinned graph coordinates. -/
def central (g : Vertex p → ℤ) : Source p := fun i => CentralDifferences.diff p g i.val

theorem spread_central (g : Vertex p → ℤ) :
    spread (central g) = CentralDifferences.diff p g := by
  have ht : total (CentralDifferences.diff p g)=0 := by
    rw [←CentralDifferences.preserves_total,CentralDifferences.forget_diff,map_zero]
  let v : DivZero (Vertex p) := ⟨_,ht⟩
  exact congrArg Subtype.val ((divisorCoords (origin p)).symm_apply_apply v)

theorem project_central (g : Vertex p → ℤ) : projectIntegral p (central g)=0 := by
  apply Subtype.ext
  change CentralDifferences.forget p (spread (central g))=0
  rw [spread_central,CentralDifferences.forget_diff]

theorem lift_central (x : Source p) (hx : projectIntegral p x=0) :
    ∃ g, central g=x := by
  have h : CentralDifferences.forget p (spread x)=0 := congrArg Subtype.val hx
  refine ⟨CentralDifferences.primitive (spread x),?_⟩
  funext i
  change CentralDifferences.diff p _ i.val=x i
  rw [CentralDifferences.primitive_exact _ h]
  exact balance_other _ _ i

private theorem pin_lap (hp : 5≤p) (t : ZMod p) (f : Vertex p → ℤ) (i : NonRoot p) :
    (reducedLaplacian p t).mulVecLin (pin (origin p) f) i =
      (laplacian p t).mulVecLin f i.val := by
  have he : zeroExtend (origin p) (pin (origin p) f) = f - fun _ => f (origin p) := by
    funext j
    by_cases h : j=origin p
    · subst j; simp
    · simp [zeroExtend,pin,h]
  rw [reducedLaplacian,←reduced_action,he,map_sub,Pi.sub_apply,sub_eq_self]
  change (∑ j, laplacian p t i.val j * f (origin p))=0
  rw [←Finset.sum_mul,Kirchhoff.row_sum_zero hp,zero_mul]

private theorem projects_lap (hp : 5≤p) (t : ZMod p) (g : AbelianPairing.Plane p → ℤ)
    (v : Away (0:AbelianPairing.Plane p)) :
    (projectIntegral p ((reducedLaplacian p t).mulVecLin
      (pin (origin p) (CentralDifferences.onPlane p g)))).val v.val =
        CentralDifferences.base p g v.val := by
  let f := CentralDifferences.onPlane p g
  have hh : CentralDifferences.forget p ((laplacian p t).mulVecLin f)=
      CentralDifferences.base p g := by
    rw [CentralDifferences.forget_lap hp]
    exact congrArg (CentralDifferences.base p) (CentralDifferences.forget_section g)
  rw [←hh]
  apply Finset.sum_congr rfl
  intro z _
  have hn : (v.val.1,v.val.2,z)≠origin p := fun h =>
    v.property (congrArg (fun a : Vertex p => (a.1,a.2.1)) h)
  let i : NonRoot p := ⟨_,hn⟩
  exact (balance_other _ _ i).trans (pin_lap hp t f i)

/-- The entire kernel of projection onto the abelian augmentation ideal
has a representative which is a single central difference, after subtracting
the actual reduced Laplacian and p-fold integral relations. -/
theorem lift_kernel (hp : 5≤p) (t : ZMod p) (x : Source p)
    (hx : integral p (projectIntegral p x)=0) :
    ∃ (g : Vertex p → ℤ) (u v : Source p),
      x-central g=(reducedLaplacian p t).mulVecLin u + p • v := by
  obtain ⟨f,r,he⟩ := (integral_relations _).mp hx
  let u := pin (origin p) (CentralDifferences.onPlane p f)
  let w := (divisorCoords (0:AbelianPairing.Plane p)).symm (fun i => r i.val)
  obtain ⟨v,hv⟩ := project_surjective p w
  let z := (reducedLaplacian p t).mulVecLin u + p • v
  have hz : projectIntegral p (x-z)=0 := by
    rw [map_sub,sub_eq_zero]
    unfold z
    rw [map_add,map_nsmul,hv]
    apply (divisorCoords (0:AbelianPairing.Plane p)).injective
    rw [map_add,map_nsmul,show divisorCoords (0:AbelianPairing.Plane p) w=(fun i => r i.val)
      from (divisorCoords _).apply_symm_apply _]
    funext i
    change (projectIntegral p x).val i.val =
      (projectIntegral p ((reducedLaplacian p t).mulVecLin u)).val i.val + p • r i.val
    unfold u
    rw [he,projects_lap hp]
    rfl
  obtain ⟨g,hg⟩ := lift_central _ hz
  exact ⟨g,u,v,by rw [hg,sub_sub_cancel]⟩

/-- The two remaining arithmetic inputs are stated on the explicit graph
Fourier sum, independently of any cleared inverse matrix. -/
def MixedVanish (hp : 5≤p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0) : Prop :=
  ∀ (v : Div p) (y : Source p), integral p (projectIntegral p y) ∈ Weak p →
    Reduces (centralTerm hp t ψ hψ (graphLift p (liftDegree t-1) v) y) (0:ZMod p)

def CentralResidue (hp : 5≤p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0)
    (C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p) : Prop :=
  ∀ a b, Reduces (centralTerm hp t ψ hψ (central a) (central b)) (C a b)

/-- All integral overlap and projection terms have been removed. The count
of rows for B/p on the actual top radical equals the product of the abelian
factor and the count of distinct central residue rows. -/
theorem middle_count (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0)
    (hcase : ¬(p=5 ∧ Exceptional t))
    (hi : CentralIntegral hp t ψ hψ) (hm : MixedVanish hp t ψ hψ)
    (C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p) (hc : CentralResidue hp t ψ hψ C)
    (hd : ¬p ∣ d)
    (hAB : reducedLaplacian p t * B = (p^3*d) • 1)
    (hB : ∀ x y : Source p, (d:K)*top K t x y = ((x ⬝ᵥ B.mulVec y:ℤ):K)) :
    Nat.card (LinearMap.range (pairing p B)) =
      p^(2*p-2-m₃ p) * Nat.card (Set.range C) := by
  have hs := inverse_symmetric hp t B _ hAB
  have hBA := reverse_certificate _ _ _ (reduced_injective hp t) hAB
  have hmem := lattice_iff hp ψ hψ hi hd hB
  let π : lattice p B →ₗ[ℤ] Weak p :=
    (((integral p).comp (projectIntegral p)).comp (lattice p B).subtype).codRestrict
      ((Weak p).restrictScalars ℤ) (fun x => (hmem x.val).mp x.property)
  have onto : Function.Surjective π := by
    intro u
    obtain ⟨v,hv⟩ := integral_onto u.val
    obtain ⟨x,hx⟩ := project_surjective p v
    have he : integral p (projectIntegral p x)=u.val := by rw [hx,hv]
    exact ⟨⟨x,(hmem x).mpr (by rw [he]; exact u.property)⟩,Subtype.ext he⟩
  let j : (Vertex p → ℤ) → lattice p B := fun a =>
    ⟨central a,(hmem _).mpr (by rw [project_central,map_zero]; exact (Weak p).zero_mem)⟩
  have hj (a) : π (j a)=0 := by
    apply Subtype.ext
    change integral p (projectIntegral p (central a))=0
    rw [project_central,map_zero]
  have hk (x) (hx : π x=0) : ∃ a, rows p d B (j a)=rows p d B x := by
    obtain ⟨a,u,v,he⟩ := lift_kernel hp t x.val (congrArg Subtype.val hx)
    refine ⟨a,?_⟩
    have h := rows_relations hs hBA (x-j a) u v he
    rw [map_sub,sub_eq_zero] at h
    exact h.symm
  obtain ⟨P,hP,hr,hw⟩ := weak_pairing hp ψ hψ
  obtain ⟨H,hco,hH⟩ := hw t hcase
  have hl (u) (hu : u ∈ H) : ∃ x, π x=u ∧ ∀ y, rows p d B x y=P u (π y) := by
    obtain ⟨v,hv⟩ := hH u hu
    let x₀ := graphLift p (liftDegree t-1) v
    have he : integral p (projectIntegral p x₀)=u.val := by
      unfold x₀
      rw [project_graphLift,hv]
    let x : lattice p B := ⟨x₀,(hmem _).mpr (by rw [he]; exact u.property)⟩
    have hx : π x=u := Subtype.ext he
    refine ⟨x,hx,?_⟩
    intro y
    have h₁ := hr (projectIntegral p x.val) (projectIntegral p y.val) (π x).property (π y).property
    have h₂ := hm v y.val (π y).property
    rw [←hx]
    exact (rows_compare hp ψ hψ hd hB hs x y).unique (by
      simpa only [add_zero] using h₁.add h₂)
  have hz : (fun a b => rows p d B (j a) (j b))=C := by
    funext a b
    have hr' := rows_compare hp ψ hψ hd hB hs (j a) (j b)
    have h0 : InversePairing.basePairing (values (K:=K) (projectIntegral p (j a).val))
        (values (projectIntegral p (j b).val)) = 0 := by
      change InversePairing.basePairing (values (K:=K) (projectIntegral p (central a))) _=_
      rw [project_central]
      simp [InversePairing.basePairing,values]
    rw [h0,mul_zero,zero_add] at hr'
    exact hr'.unique (hc a b)
  letI : Finite (LinearMap.range (rows p d B)) := rows_finite
  rw [rows_card hd,IntegralSplitting.count π onto (rows p d B) (rows_symmetric hs)
    P hP H hco hl j hj hk,weak_dim hp,hz]

theorem middle_multiplicity (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0)
    (hcase : ¬(p=5 ∧ Exceptional t))
    (hi : CentralIntegral hp t ψ hψ) (hm : MixedVanish hp t ψ hψ)
    (C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p) (hc : CentralResidue hp t ψ hψ C)
    (hcard : Nat.card (Set.range C)=p^((depth t-1)^2)) (hd : ¬p ∣ d)
    (hAB : reducedLaplacian p t * B = (p^3*d) • 1)
    (hB : ∀ x y : Source p, (d:K)*top K t x y = ((x ⬝ᵥ B.mulVec y:ℤ):K)) :
    Nat.card (LinearMap.range (pairing p B)) = p^(m₂ t) := by
  rw [middle_count hp ψ hψ hcase hi hm C hc hd hAB hB,hcard,←pow_add,Branches.second_formula hp]

end
end Heisenberg.GraphRows
