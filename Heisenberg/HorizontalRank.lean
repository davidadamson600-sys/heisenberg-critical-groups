import Heisenberg.GraphPresentation
import Heisenberg.BranchCoisotropy
import Heisenberg.RankExtension
import Heisenberg.QuadraticField

namespace Heisenberg.GraphPresentation

open Branches RankExtension
noncomputable section
variable {k K : Type*} [Field k] [Field K] {p : ℕ} [Fact p.Prime]

def verticalShift (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] : Module.End k (Plane p → k) where
  toFun f v := f (v-(0,1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chart_vertical [CharP k p] (f : Plane p → k) :
    chart k p (verticalShift k p f - f) = yGen k p * chart k p f := by
  obtain ⟨g,rfl⟩ := (coefficients k p).surjective f
  have he : verticalShift k p (coefficients k p g) = coefficients k p ((β k p : Chain k p)*g) := by
    funext v
    change g (v-(0,1)) = ((AddMonoidAlgebra.single (0,1) (1:k):Chain k p)*g) v
    rw [AddMonoidAlgebra.single_mul_apply,one_mul,sub_eq_add_neg,add_comm]
  rw [map_sub,he,chart_coefficients,chart_coefficients,map_mul,evaluate_β,
    add_mul,one_mul,add_sub_cancel_left]

abbrev Aug (k : Type*) [Field k] (p : ℕ) := ↥(part k (augmentation k p) 1)
abbrev T (k : Type*) [Field k] (p : ℕ) := horizontalOp k (augmentation k p) 1 (xGen k p)
abbrev X (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] := shift k p - 1

/-- Present the translated augmentation space together with the Laplacian
relations on the original coefficient space. -/
def stacked (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (d : ℕ) :
    ((Fin 3 × Plane p) → k) →ₗ[k] (Plane p → k) where
  toFun f := lap k p (fun v => f (0,v)) + (X k p ^ d)
    (X k p (fun v => f (1,v)) + (verticalShift k p - 1) (fun v => f (2,v)))
  map_add' f g := by
    have he (i : Fin 3) : (fun v => (f+g) (i,v)) =
        (fun v => f (i,v)) + (fun v => g (i,v)) := rfl
    simp only [he,map_add]
    abel
  map_smul' c f := by
    have he (i : Fin 3) : (fun v => (c • f) (i,v)) = c • (fun v => f (i,v)) := rfl
    simp only [he,map_smul,smul_add,RingHom.id_apply]
    rw [←smul_add,map_smul]

variable [CharP k p]

omit [CharP k p] in
theorem stacked_contains (d : ℕ) :
    LinearMap.range (lap k p) ≤ LinearMap.range (stacked k p d) := by
  rintro _ ⟨g,rfl⟩
  refine ⟨fun a => if a.1=0 then g a.2 else 0,?_⟩
  change lap k p g + (X k p ^ d) (X k p 0 + (verticalShift k p - 1) 0) = _
  rw [map_zero,map_zero,add_zero,map_zero,add_zero]

theorem chart_iterate (d : ℕ) (g : Plane p → k) :
    chart k p ((X k p ^ d) g) = xGen k p ^ d * chart k p g := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',Module.End.mul_apply]
    change chart k p (shift k p ((X k p ^ d) g) - ((X k p ^ d) g)) = _
    rw [chart_difference,ih,pow_succ',mul_assoc]

set_option maxHeartbeats 550000 in
theorem stacked_chart (d : ℕ) :
    (LinearMap.range (stacked k p d)).map (chart k p) =
    (LinearMap.range (T k p ^ d)).map (part k (augmentation k p) 1).subtype := by
  have he (f : Fin 3 × Plane p → k) : chart k p (stacked k p d f) =
      xGen k p ^ d * (xGen k p * chart k p (fun v => f (1,v)) +
        yGen k p * chart k p (fun v => f (2,v))) := by
    have hz : chart k p (lap k p (fun v => f (0,v))) = 0 := by
      rw [←LinearMap.mem_ker,chart_kernel]
      exact ⟨_,rfl⟩
    change chart k p (lap k p _ + (X k p ^ d)
      (X k p _ + (verticalShift k p - 1) _)) = _
    rw [map_add,hz,zero_add,chart_iterate,map_add]
    have hx (a : Plane p → k) : chart k p (X k p a) = xGen k p * chart k p a := chart_difference a
    have hy (b : Plane p → k) : chart k p ((verticalShift k p - 1) b) =
        yGen k p * chart k p b := chart_vertical b
    rw [hx,hy]
  ext z
  constructor
  · rintro ⟨_,⟨f,rfl⟩,rfl⟩
    let g := chart k p (fun v => f (1,v))
    let h := chart k p (fun v => f (2,v))
    have hm : xGen k p*g+yGen k p*h ∈ part k (augmentation k p) 1 := by
      change _ ∈ (augmentation k p)^1
      rw [pow_one,augmentation,Ideal.mem_span_pair]
      exact ⟨g,h,by ring⟩
    refine ⟨_,⟨⟨_,hm⟩,rfl⟩,?_⟩
    rw [he]
    exact horizontal_power d _
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    have hm := u.property
    change u.val ∈ (augmentation k p)^1 at hm
    have hm' : u.val ∈ augmentation k p := by simpa only [pow_one] using hm
    obtain ⟨g,h,hu⟩ := Ideal.mem_span_pair.mp hm'
    obtain ⟨a,ha⟩ := chart_surjective g
    obtain ⟨b,hb⟩ := chart_surjective h
    let f : Fin 3 × Plane p → k := fun i => if i.1=1 then a i.2 else b i.2
    refine ⟨_,⟨f,rfl⟩,?_⟩
    rw [he]
    change xGen k p ^ d * (xGen k p * chart k p a + yGen k p * chart k p b) =
      ((T k p ^ d) u).val
    rw [horizontal_power,ha,hb,←hu]
    ring

private theorem restriction_rank {U V : Type*} [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] [AddCommGroup V] [Module k V] (q : U →ₗ[k] V)
    (S : Submodule k U) (h : LinearMap.ker q ≤ S) :
    Module.finrank k (S.map q) + Module.finrank k (LinearMap.ker q) = Module.finrank k S := by
  let g := q.comp S.subtype
  have hr : LinearMap.range g=S.map q := by
    ext v
    exact ⟨fun ⟨u,hu⟩ => ⟨u.val,u.property,hu⟩,fun ⟨u,hu,he⟩ => ⟨⟨u,hu⟩,he⟩⟩
  have hk : (LinearMap.ker g).map S.subtype = LinearMap.ker q := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro hv
      exact ⟨⟨v,h hv⟩,hv,rfl⟩
  rw [←hr,←hk,Submodule.finrank_map_subtype_eq]
  exact g.finrank_range_add_finrank_ker

theorem stacked_rank (d : ℕ) :
    Module.finrank k (LinearMap.range (T k p ^ d)) +
      Module.finrank k (LinearMap.range (lap k p)) =
    Module.finrank k (LinearMap.range (stacked k p d)) := by
  have h := restriction_rank (chart k p) (LinearMap.range (stacked k p d))
    (by rw [chart_kernel]; exact stacked_contains d)
  rw [stacked_chart,Submodule.finrank_map_subtype_eq,chart_kernel] at h
  exact h

section Extension
variable [Algebra k K] [CharP K p]

omit [CharP k p] [CharP K p] in
private theorem extend_lap (f : Plane p → k) :
    lap K p (extend K f) = extend K (lap k p f) := by
  funext i
  simp [lap,extend,map_ofNat]

omit [CharP k p] [CharP K p] in
private theorem extend_X (d : ℕ) (f : Plane p → k) :
    (X K p ^ d) (extend K f) = extend K ((X k p ^ d) f) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
    funext i
    simp [X,shift,extend]

omit [CharP k p] [CharP K p] in
private theorem extend_stack (d : ℕ) (f : Fin 3 × Plane p → k) :
    stacked K p d (extend K f) = extend K (stacked k p d f) := by
  let f₀ := fun v => f (0,v)
  let a := fun v => f (1,v)
  let b := fun v => f (2,v)
  have he : X K p (extend K a) + (verticalShift K p - 1) (extend K b) =
      extend K (X k p a + (verticalShift k p - 1) b) := by
    funext i
    simp [extend,X,shift,verticalShift]
  change lap K p (extend K f₀) + (X K p ^ d)
    (X K p (extend K a) + (verticalShift K p - 1) (extend K b)) = _
  rw [he,extend_X,extend_lap]
  funext i
  simp [extend,stacked,f₀,a,b]

/-- Exact transport of each power rank from a splitting field back to k. -/
theorem descend_rank (d : ℕ) :
    Module.finrank K (LinearMap.range (T K p ^ d)) =
      Module.finrank k (LinearMap.range (T k p ^ d)) := by
  have h₀ := RankExtension.rank_eq (lap k p) (lap K p) extend_lap
  have h₁ := RankExtension.rank_eq (stacked k p d) (stacked K p d) (extend_stack d)
  rw [←stacked_rank,←stacked_rank,h₀] at h₁
  exact Nat.add_right_cancel h₁

end Extension

/-- All horizontal power ranks over the original residue field, including
the inert primes. The auxiliary field is the residue of a maximal ideal
over the quadratic; the result has no splitting hypothesis. -/
theorem horizontal_rank (hp : 5≤p) {d : ℕ} (hd : d+1≤p) :
    Module.finrank k (LinearMap.range (T k p ^ d)) = 2*(p-(1+d)) := by
  obtain ⟨K,hK,hk,ω,hω⟩ := splitting_field k
  letI : Field K := hK
  letI : Algebra k K := hk
  letI : CharP K p := charP_of_injective_algebraMap' k K p
  obtain ⟨D⟩ := graph_axes hp ω hω
  rw [←descend_rank (K:=K)]
  exact D.rank_shift (by decide : 0<1) (by omega : 1+d≤p)

theorem horizontal_profile (hp : 5≤p) :
    Module.finrank k (Aug k p)=2*(p-1) ∧ T k p ^ (p-1)=0 ∧
    Module.finrank k (LinearMap.ker (T k p))=2 := by
  letI : FiniteDimensional k (A k p) := .of_surjective (chart k p) chart_surjective
  have h₀ := horizontal_rank (k:=k) hp (by omega : 0+1≤p)
  rw [pow_zero,Module.End.one_eq_id,LinearMap.range_id,finrank_top] at h₀
  have h₁ := horizontal_rank (k:=k) hp (by omega : 1+1≤p)
  rw [pow_one] at h₁
  have h₂ := horizontal_rank (k:=k) hp (by omega : p-1+1≤p)
  refine ⟨h₀,?_,?_⟩
  · rw [←LinearMap.range_eq_bot,←Submodule.finrank_eq_zero]
    omega
  · have h := (T k p).finrank_range_add_finrank_ker
    rw [h₁,h₀] at h
    omega

end
end Heisenberg.GraphPresentation
