import Heisenberg.GraphOrder
import Heisenberg.FourierPairing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Algebra.Rat

namespace Heisenberg.InversePairing

open Fourier

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharZero k]

def reduced (t : ZMod p) : Matrix (NonRoot p) (NonRoot p) k :=
  (reducedLaplacian p t).map (Int.castRingHom k)

theorem reduced_unit (hp : 5 ≤ p) (t : ZMod p) : IsUnit (reduced (k := k) t).det := by
  apply isUnit_iff_ne_zero.mpr
  change ((Int.castRingHom k).mapMatrix (reducedLaplacian p t)).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr (reduced_det_ne_zero hp t)

def pin (v : NonRoot p → k) (w : Vertex p) : k :=
  if h : w=origin p then 0 else v ⟨w,h⟩

omit [CharZero k] in
theorem restricted_action (t : ZMod p) (a : Vertex p → k) (ha : a (origin p) = 0) (i : NonRoot p) :
    (scalarLap t).mulVec a i.val = (reduced t).mulVec (fun j => a j.val) i := by
  change (∑ v, scalarLap t i.val v * a v) = ∑ j : NonRoot p, scalarLap t i.val j.val * a j.val
  rw [← (Equiv.optionSubtypeNe (origin p)).sum_comp, Fintype.sum_option]
  simp [ha]

omit [CharZero k] in
theorem scalar_symm (t : ZMod p) (i j : Vertex p) :
    scalarLap (k := k) t i j = scalarLap t j i := by
  by_cases h : i=j
  · subst j; rfl
  · by_cases ha : (graph p t).Adj i j
    · simp [scalarLap,laplacian,h,Ne.symm h,ha,ha.symm]
    · have hb : ¬(graph p t).Adj j i := fun hf => ha hf.symm
      simp [scalarLap,laplacian,h,Ne.symm h,ha,hb]

omit [CharZero k] in
theorem sum_lap (hp : 5 ≤ p) (t : ZMod p) (a : Vertex p → k) :
    ∑ v, (scalarLap t).mulVec a v = 0 := by
  have hc (w : Vertex p) : (∑ v, scalarLap (k := k) t v w) = 0 := by
    simp_rw [scalar_symm t _ w]
    simpa [Matrix.mulVec,dotProduct] using scalarLap_apply hp t (fun _ => (1:k)) w
  simp only [Matrix.mulVec,dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,hc,zero_mul]
  simp

/-- The actual inverse reduced Laplacian, with the root potential set to zero. -/
noncomputable def potential (t : ZMod p) (g : Vertex p → k) : Vertex p → k :=
  pin ((reduced t)⁻¹.mulVec (fun i => g i.val))

theorem solve_lap (hp : 5 ≤ p) (t : ZMod p) (g : Vertex p → k) (hg : ∑ v, g v = 0) :
    (scalarLap t).mulVec (potential t g) = g := by
  have ho : potential t g (origin p) = 0 := by simp [potential,pin]
  have hn (i : NonRoot p) : (scalarLap t).mulVec (potential t g) i.val = g i.val := by
    rw [restricted_action _ _ ho]
    simp only [potential,pin,dif_neg i.property]
    have e : (fun j : NonRoot p => pin ((reduced t)⁻¹.mulVec (fun r => g r.val)) j.val) =
        (reduced t)⁻¹.mulVec (fun r => g r.val) := funext (fun j => dif_neg j.property)
    change (reduced t).mulVec (fun j : NonRoot p => pin ((reduced t)⁻¹.mulVec (fun r => g r.val)) j.val) i = _
    rw [e,Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (reduced_unit hp t), Matrix.one_mulVec]
  have hall := sum_lap hp t (potential t g)
  rw [← (Equiv.optionSubtypeNe (origin p)).sum_comp, Fintype.sum_option] at hall hg
  simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,hn] at hall hg
  funext v
  by_cases hv : v=origin p
  · subst v
    exact add_right_cancel (hall.trans hg.symm)
  · exact hn ⟨v,hv⟩

theorem kernel_constant (hp : 5 ≤ p) (t : ZMod p) (a : Vertex p → k) (h : (scalarLap t).mulVec a = 0)
    (v : Vertex p) : a v = a (origin p) := by
  let b := a - fun _ => a (origin p)
  have hc : (scalarLap t).mulVec (fun _ => a (origin p)) = 0 := by
    funext j
    simp [scalarLap_apply hp,nsmul_eq_mul]
  have hb : (scalarLap t).mulVec b = 0 := by simp [b, Matrix.mulVec_sub, h, hc]
  have ho : b (origin p) = 0 := by simp [b]
  have hn : (reduced t).mulVec (fun j : NonRoot p => b j.val) = 0 := by
    funext i; rw [← restricted_action _ _ ho]; exact congrFun hb i.val
  have hz := congrArg (reduced t)⁻¹.mulVec hn
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (reduced_unit hp t),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hz
  by_cases hv : v=origin p
  · rw [hv]
  · exact sub_eq_zero.mp (congrFun hz ⟨v,hv⟩)

def blockLin (t : ZMod p) (χ ψ : AddChar (ZMod p) k) :
    (ZMod p → k) →ₗ[k] (ZMod p → k) where
  toFun := block t χ ψ
  map_add' a b := by ext x; simp [block]; ring
  map_smul' c a := by ext x; simp [block]; ring

theorem block_bijective (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0)
    (u s : ZMod p) (hs : s ≠ 0) :
    Function.Bijective (blockLin t (dilate ψ u) (dilate ψ s)) := by
  have hi : Function.Injective (blockLin t (dilate ψ u) (dilate ψ s)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    have hw : (scalarLap t).mulVec (wave (dilate ψ u) (dilate ψ s) a) = 0 := by
      rw [block_action hp]
      change wave (dilate ψ u) (dilate ψ s) ((blockLin t (dilate ψ u) (dilate ψ s)) a) = _
      rw [ha]
      funext v
      simp [wave]
    obtain ⟨r,hr⟩ := AddChar.ne_one_iff.mp hψ
    funext x
    have h := (kernel_constant hp t _ hw (x,0,r/s)).trans (kernel_constant hp t _ hw (x,0,0)).symm
    have e : s*(r/s) = r := by field_simp
    simp [wave,dilate,e] at h
    exact eq_zero_of_mul_eq_self_left hr h
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

noncomputable def coords (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0)
    (g : Vertex p → k) : ZMod p → ZMod p → ZMod p → k :=
  (Equiv.ofBijective _ (expand_bijective ψ hψ)).symm g

theorem expand_coords (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0) (g : Vertex p → k) :
    expand ψ (coords ψ hψ g) = g := (Equiv.ofBijective _ (expand_bijective ψ hψ)).apply_symm_apply _

theorem coords_lap (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0)
    (g : Vertex p → k) (u s : ZMod p) :
    coords ψ hψ ((scalarLap t).mulVec g) u s =
    block t (dilate ψ u) (dilate ψ s) (coords ψ hψ g u s) := by
  have h : coords ψ hψ ((scalarLap t).mulVec g) =
      fun u s => block t (dilate ψ u) (dilate ψ s) (coords ψ hψ g u s) := by
    apply (expand_bijective ψ hψ).injective
    rw [expand_coords, ← expand_blocks hp, expand_coords]
  exact congrFun (congrFun h u) s

noncomputable def solveBlock (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0)
    (u s : ZMod p) (hs : s ≠ 0) :=
  (LinearEquiv.ofBijective _ (block_bijective hp t ψ hψ u s hs)).symm

theorem inverse_coords (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0)
    (g : Vertex p → k) (hg : ∑ v, g v = 0) (u s : ZMod p) (hs : s ≠ 0) :
    coords ψ hψ (potential t g) u s = solveBlock hp t ψ hψ u s hs (coords ψ hψ g u s) := by
  apply (LinearEquiv.ofBijective _ (block_bijective hp t ψ hψ u s hs)).injective
  change block t (dilate ψ u) (dilate ψ s) (coords ψ hψ (potential t g) u s) = _
  rw [← coords_lap hp, solve_lap hp t g hg]
  exact ((LinearEquiv.ofBijective _ (block_bijective hp t ψ hψ u s hs)).apply_symm_apply _).symm

def project (g : Vertex p → k) (x y : ZMod p) : k := ∑ z, g (x,y,z)

def baseLap (q : ZMod p → ZMod p → k) (x y : ZMod p) : k :=
  6*q x y - (q (x+1) y + q x (y+1) + q (x+1) (y+1) +
    q (x-1) y + q x (y-1) + q (x-1) (y-1))

omit [CharZero k] in
theorem project_lap (hp : 5 ≤ p) (t : ZMod p) (g : Vertex p → k) (x y : ZMod p) :
    project ((scalarLap t).mulVec g) x y = baseLap (project g) x y := by
  have shift (a b c : ZMod p) : (∑ z, g (a,b,z+c)) = ∑ z, g (a,b,z) :=
    Equiv.sum_comp (Equiv.addRight c) (fun z => g (a,b,z))
  simp [project,baseLap,scalarLap_apply hp,Fin.sum_univ_succ,six,stepA,stepB,stepC,backA,backB,
    backC,Finset.sum_sub_distrib,Finset.sum_add_distrib, ← Finset.mul_sum, sub_eq_add_neg,
    add_assoc,shift]

omit [CharZero k] in
theorem lift_lap (hp : 5 ≤ p) (t : ZMod p) (q : ZMod p → ZMod p → k) (v : Vertex p) :
    (scalarLap t).mulVec (fun v : Vertex p => q v.1 v.2.1) v = baseLap q v.1 v.2.1 := by
  obtain ⟨x,y,z⟩ := v
  simp [scalarLap_apply hp,baseLap,Fin.sum_univ_succ,six,stepA,stepB,stepC,backA,backB,backC]
  ring

theorem projected_potential (hp : 5 ≤ p) (t : ZMod p) (g : Vertex p → k) (hg : ∑ v, g v = 0) :
    baseLap (project (potential t g)) = project g := by
  funext x y
  rw [← project_lap hp, solve_lap hp t g hg]

theorem project_expand (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0) (a : ZMod p → ZMod p → ZMod p → k)
    (x y : ZMod p) : project (expand ψ a) x y = (p:k)*synth ψ (fun u => a u 0 x) y := by
  have term (u s : ZMod p) : (∑ z, ψ (u*y)*ψ (s*z)*a u s x) =
      if s=0 then (p:k)*(ψ (u*y)*a u 0 x) else 0 := by
    simp_rw [show ∀ z, ψ (u*y)*ψ (s*z)*a u s x = ψ (s*z)*(ψ (u*y)*a u s x) from fun _ => by ring]
    rw [← Finset.sum_mul,orthogonality ψ hψ]
    split_ifs with hs
    · rw [hs]
    · rw [zero_mul]
  have inner (u : ZMod p) : (∑ z, ∑ s, ψ (u*y)*ψ (s*z)*a u s x) = (p:k)*(ψ (u*y)*a u 0 x) := by
    rw [Finset.sum_comm]
    simp_rw [term]
    simp
  change (∑ z, expand ψ a (x,y,z)) = _
  simp only [expand, Finset.sum_apply, wave, dilate,AddChar.coe_mk]
  rw [Finset.sum_comm]
  simp_rw [inner]
  exact (Finset.mul_sum ..).symm

theorem base_parseval (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0) (a b : ZMod p → ZMod p → ZMod p → k) :
    (∑ x, ∑ y, project (expand ψ a) x y * project (expand ψ b) x y) =
      (p:k)^3 * ∑ x, ∑ u, a u 0 x*b (-u) 0 x := by
  simp_rw [project_expand ψ hψ]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [show ∀ A B : k, ((p:k)*A)*((p:k)*B) = (p:k)^2*(A*B) from fun _ _ => by ring]
  rw [← Finset.mul_sum,parseval ψ hψ]
  ring

/-- Inverse pairing of the actual reduced integer matrix after scalar extension.
Integral degree-zero coefficient vectors enter this formula by the natural casts. -/
noncomputable def pairing (t : ZMod p) (h g : Vertex p → k) : k :=
  ∑ v, h v * potential t g v

/-- The nontrivial central Fourier modes in the normalized character coordinates. -/
noncomputable def nonlinear (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0)
    (h g : Vertex p → k) : k :=
  ∑ x, ∑ u, ∑ s : {s : ZMod p // s ≠ 0}, coords ψ hψ h u s.val x *
    solveBlock hp t ψ hψ (-u) (-s.val) (neg_ne_zero.mpr s.property) (coords ψ hψ g (-u) (-s.val)) x

theorem orbit_inverse_pairing (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0)
    (h g : Vertex p → k) (hg : ∑ v, g v = 0) :
    (p:k)^2 * pairing t h g =
      (p:k) * (∑ x, ∑ y, project h x y * project (potential t g) x y) +
      (p:k)^4 * nonlinear hp t ψ hψ h g := by
  let a := coords ψ hψ h
  let b := coords ψ hψ (potential t g)
  have e₁ : expand ψ a = h := expand_coords ψ hψ h
  have e₂ : expand ψ b = potential t g := expand_coords ψ hψ _
  have full := graph_parseval ψ hψ a b
  have base := base_parseval ψ hψ a b
  rw [e₁,e₂] at full base
  change pairing t h g = _ at full
  have split (x u : ZMod p) : (∑ s, a u s x * b (-u) (-s) x) =
      a u 0 x*b (-u) 0 x + ∑ s : {s : ZMod p // s ≠ 0}, a u s.val x * b (-u) (-s.val) x := by
    rw [← (Equiv.optionSubtypeNe (0:ZMod p)).sum_comp, Fintype.sum_option]
    simp
  simp_rw [split,Finset.sum_add_distrib] at full
  have nonlin : (∑ x, ∑ u, ∑ s : {s : ZMod p // s ≠ 0}, a u s.val x * b (-u) (-s.val) x) =
      nonlinear hp t ψ hψ h g := by
    unfold nonlinear
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro s _
    change _ * coords ψ hψ (potential t g) (-u) (-s.val) x = _
    rw [inverse_coords hp t ψ hψ g hg _ _ (neg_ne_zero.mpr s.property)]
  rw [nonlin] at full
  rw [full,base]
  ring

/-- Independent pinned inverse on the abelian triangular graph, on its image. -/
noncomputable def basePotential (g : ZMod p → ZMod p → k) : ZMod p → ZMod p → k := by
  classical
  exact if H : ∃ q, q 0 0 = 0 ∧ baseLap q = g then Classical.choose H else 0

theorem base_uniqueness (hp : 5 ≤ p) {q r : ZMod p → ZMod p → k} (he : baseLap q = baseLap r)
    (x y : ZMod p) : q x y - r x y = q 0 0 - r 0 0 := by
  let Q (v : Vertex p) := q v.1 v.2.1
  let R (v : Vertex p) := r v.1 v.2.1
  have hw : (scalarLap (0:ZMod p)).mulVec (Q-R) = 0 := by
    rw [Matrix.mulVec_sub]
    apply sub_eq_zero.mpr
    funext v
    exact (lift_lap hp 0 q v).trans ((congrFun (congrFun he v.1) v.2.1).trans (lift_lap hp 0 r v).symm)
  exact kernel_constant hp 0 (Q-R) hw (x,y,0)

theorem basePotential_proj (hp : 5 ≤ p) (t : ZMod p) (g : Vertex p → k) (hg : ∑ v, g v = 0)
    (x y : ZMod p) : basePotential (project g) x y =
      project (potential t g) x y - project (potential t g) 0 0 := by
  classical
  let q := project (potential t g)
  have he := projected_potential hp t g hg
  have hs : ∃ r, r 0 0 = 0 ∧ baseLap r = project g := by
    refine ⟨fun a b => q a b - q 0 0, sub_self _, ?_⟩
    rw [← he]
    funext a b
    change baseLap (fun a b => q a b - q 0 0) a b = baseLap q a b
    simp only [baseLap]
    ring
  have spec : basePotential (project g) 0 0 = 0 ∧ baseLap (basePotential (project g)) = project g := by
    simpa only [basePotential,dif_pos hs] using Classical.choose_spec hs
  have hh := base_uniqueness hp (spec.2.trans he.symm) x y
  rw [spec.1,zero_sub] at hh
  linear_combination hh

noncomputable def basePairing (h g : ZMod p → ZMod p → k) : k :=
  ∑ x, ∑ y, h x y * basePotential g x y

theorem basePairing_project (hp : 5 ≤ p) (t : ZMod p) (h g : Vertex p → k) (hh : ∑ v, h v = 0)
    (hg : ∑ v, g v = 0) :
    basePairing (project h) (project g) = ∑ x, ∑ y, project h x y * project (potential t g) x y := by
  have sumh : (∑ x, ∑ y, project h x y) = 0 := by simpa [project,Fintype.sum_prod_type] using hh
  simp only [basePairing,basePotential_proj hp t g hg,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    sumh,zero_mul,sub_zero]

/-- Unnormalized integral Fourier numerators. Synthesis is a plain character sum,
and no division occurs here. -/
def raw (ψ : AddChar (ZMod p) k) (g : Vertex p → k) (u s x : ZMod p) : k :=
  synth ψ (fun z => synth ψ (fun y => g (x,y,z)) (-u)) (-s)

theorem raw_expand (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0)
    (a : ZMod p → ZMod p → ZMod p → k) (u s x : ZMod p) :
    raw ψ (expand ψ a) u s x = (p:k)^2 * a u s x := by
  have inner (z : ZMod p) : synth ψ (fun y => expand ψ a (x,y,z)) (-u) =
      (p:k)*synth ψ (fun s => a u s x) z := by
    simp_rw [expand_apply]
    simpa using synth_twice ψ hψ (fun u => synth ψ (fun s => a u s x) z) (-u)
  unfold raw
  simp_rw [inner]
  change synth ψ ((p:k) • synth ψ (fun s => a u s x)) (-s) = _
  rw [map_smul]
  simp [synth_twice ψ hψ, pow_two,mul_assoc]

theorem raw_coords (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0) (g : Vertex p → k) (u s x : ZMod p) :
    raw ψ g u s x = (p:k)^2 * coords ψ hψ g u s x := by
  simpa only [expand_coords] using raw_expand ψ hψ (coords ψ hψ g) u s x

/-- Finite-orbit version of the rational inverse formula, using actual
inverse central blocks and unnormalized Fourier numerators. -/
theorem inverse_formula (hp : 5 ≤ p) (t : ZMod p) (ψ : AddChar (ZMod p) k) (hψ : ψ ≠ 0)
    (h g : Vertex p → k) (hh : ∑ v, h v = 0) (hg : ∑ v, g v = 0) :
    (p:k)^2 * pairing t h g = (p:k) * basePairing (project h) (project g) +
      ∑ x, ∑ u, ∑ s : {s : ZMod p // s ≠ 0}, raw ψ h u s.val x *
        solveBlock hp t ψ hψ (-u) (-s.val) (neg_ne_zero.mpr s.property) (raw ψ g (-u) (-s.val)) x := by
  rw [orbit_inverse_pairing hp t ψ hψ h g hg,basePairing_project hp t h g hh hg]
  congr 1
  unfold nonlinear
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro s _
  have e : raw ψ g (-u) (-s.val) = (p:k)^2 • coords ψ hψ g (-u) (-s.val) :=
    funext (raw_coords ψ hψ g _ _)
  rw [e,map_smul,raw_coords ψ hψ]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

/-- The abelian inverse is defined for every degree-zero input and returns the unique
solution whose root potential is zero. -/
theorem abelian_inverse_spec (hp : 5 ≤ p) (g : ZMod p → ZMod p → k) (hg : ∑ x, ∑ y, g x y = 0) :
    basePotential g 0 0 = 0 ∧ baseLap (basePotential g) = g := by
  let G (v : Vertex p) := if v.2.2 = 0 then g v.1 v.2.1 else 0
  have pr : project G = g := by ext x y; simp [project,G]
  have hG : ∑ v, G v = 0 := by simpa [G,Fintype.sum_prod_type] using hg
  let q := project (potential 0 G)
  have eqn : baseLap q = g := (projected_potential hp 0 G hG).trans pr
  have hq (x y) : basePotential g x y = q x y-q 0 0 := by
    rw [← pr]; exact basePotential_proj hp 0 G hG x y
  constructor
  · simp [hq]
  · calc
      baseLap (basePotential g) = baseLap q := by
        ext x y
        simp only [baseLap,hq]
        ring
      _ = g := eqn

/-- A nontrivial pth root in a characteristic-zero field supplies the character
needed to use the Fourier formula. -/
def rootChar (ζ : k) (hz : ζ^p = 1) : AddChar (ZMod p) k where
  toFun x := ζ^x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have hmod (n : ℕ) : ζ^(n%p) = ζ^n := by
      calc
        ζ^(n%p) = ζ^(n%p + p*(n/p)) := by simp [pow_add,pow_mul,hz]
        _ = ζ^n := by rw [Nat.mod_add_div]
    rw [ZMod.val_add, hmod, pow_add]

omit [CharZero k] in
theorem rootChar_nonzero {ζ : k} (hz : ζ^p=1) (hne : ζ ≠ 1) : rootChar ζ hz ≠ 0 := by
  intro he
  have h := DFunLike.congr_fun he (1 : ZMod p)
  have h1 : (1:ZMod p).val = 1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  exact hne (by simpa [rootChar,h1] using h)

/-- Extension of the coefficient field carries the rational solution to the solution
of the scalar-extended *same integer matrix*. -/
theorem potential_base_change (hp : 5 ≤ p) (t : ZMod p) (g : Vertex p → ℚ) (hg : ∑ v, g v = 0) :
    potential (k := k) t (fun v => algebraMap ℚ k (g v)) =
      fun v => algebraMap ℚ k (potential t g v) := by
  let F : ℚ →+* k := algebraMap ℚ k
  have hsum : (∑ v, F (g v)) = 0 := by rw [← map_sum, hg, map_zero]
  have source := solve_lap hp t g hg
  have target := solve_lap hp t (fun v => F (g v)) hsum
  have hm (v : Vertex p) :
      (scalarLap t).mulVec (fun w => F (potential t g w)) v = F (g v) := by
    rw [← congrFun source v]
    simp [Matrix.mulVec,dotProduct,scalarLap,F]
  let w := potential t (fun v => F (g v)) - fun v => F (potential t g v)
  have hw : (scalarLap t).mulVec w = 0 := by
    rw [show w = _ from rfl, Matrix.mulVec_sub, target, funext hm, sub_self]
  have ho : w (origin p) = 0 := by simp [w,potential,pin]
  funext v
  exact sub_eq_zero.mp ((kernel_constant hp t w hw v).trans ho)

theorem pairing_base_change (hp : 5 ≤ p) (t : ZMod p) (h g : Vertex p → ℚ) (hg : ∑ v, g v = 0) :
    pairing t (fun v => algebraMap ℚ k (h v)) (fun v => algebraMap ℚ k (g v)) =
      algebraMap ℚ k (pairing t h g) := by
  simp only [pairing,potential_base_change hp t g hg,map_sum,map_mul]

end Heisenberg.InversePairing
