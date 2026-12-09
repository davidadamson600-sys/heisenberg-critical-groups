import Heisenberg.HorizontalRank
import Heisenberg.CentralDifferences

namespace Heisenberg.GraphPresentation

open Branches AbelianLattice Lattice CentralDifferences
noncomputable section
variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

private def zeroCoord (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] : N p k :=
  ⟨0,zero_pow (Fact.out : p.Prime).ne_zero⟩

/-- Evaluation at the augmentation point. -/
def mass (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] : A k p →ₐ[k] k :=
  evalHom p false (zeroCoord k p) (zeroCoord k p) (by simp [relation,equation,zeroCoord])

omit [CharP k p] in
theorem mass_x : mass k p (xGen k p)=0 := eval_false _ _ _ _ _

omit [CharP k p] in
theorem mass_y : mass k p (yGen k p)=0 := eval_true _ _ _ _ _

omit [CharP k p] in
theorem mass_kernel (v : A k p) : mass k p v=0 ↔ v ∈ augmentation k p := by
  have h (u : A k p) (hu : u ∈ augmentation k p) : mass k p u=0 := by
    obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp hu
    rw [map_add,map_mul,map_mul,mass_x,mass_y,mul_zero,mul_zero,add_zero]
  refine ⟨fun hv => ?_,h v⟩
  obtain ⟨c,hc⟩ := scalar_mod v
  have he := h _ hc
  rw [map_sub,hv,AlgHom.commutes,zero_sub,neg_eq_zero] at he
  change c=0 at he
  simpa [he] using hc

theorem mass_chart (f : Plane p → k) : mass k p (chart k p f)=∑ i, f i := by
  have h (i : Plane p) : mass k p (chart k p (Pi.single i 1)) = 1 := by
    have he : Pi.single i (1:k) = coefficients k p (point k i) := by
      exact (Finsupp.linearEquivFunOnFinite_single k k (Plane p) i (1:k)).symm
    rw [he,chart_coefficients,evaluate_point,map_mul,map_pow,map_pow,map_add,map_add,
      mass_x,mass_y,map_one,add_zero,one_pow,one_pow,one_mul]
  have hsum : f=∑ i, f i • (Pi.single i (1:k) : Plane p → k) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hsum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,h,smul_eq_mul,mul_one]

/-- Integral divisors map to the augmentation ideal, with the original
horizontal coordinate and its filtration preserved. -/
def integral (p : ℕ) [Fact p.Prime] : DivZero (Plane p) →ₗ[ℤ] Aug (ZMod p) p where
  toFun v := ⟨chart (ZMod p) p (fun i => (v.val i : ZMod p)),by
    change _ ∈ (augmentation (ZMod p) p)^1
    rw [pow_one,←mass_kernel,mass_chart,←Int.cast_sum]
    rw [show (∑ i, v.val i)=0 from v.property,Int.cast_zero]⟩
  map_add' v w := by
    apply Subtype.ext
    change chart (ZMod p) p (fun i => ((v.val i+w.val i:ℤ):ZMod p)) = _ + _
    simp only [Int.cast_add]
    exact map_add (chart (ZMod p) p) (fun i => (v.val i : ZMod p)) (fun i => (w.val i : ZMod p))
  map_smul' c v := by
    apply Subtype.ext
    change chart (ZMod p) p (fun i => ((c*v.val i:ℤ):ZMod p)) =
      c • chart (ZMod p) p (fun i => (v.val i : ZMod p))
    simp only [Int.cast_mul]
    rw [←map_zsmul]
    congr 1
    funext i
    rw [Pi.smul_apply,zsmul_eq_mul]

theorem integral_zero_iff (v : DivZero (Plane p)) :
    integral p v=0 ↔ ∃ q : Plane p → ZMod p, lap (ZMod p) p q=(fun i => (v.val i:ZMod p)) := by
  rw [←Subtype.coe_inj]
  change chart (ZMod p) p (fun i => (v.val i : ZMod p)) = 0 ↔ _
  rw [←LinearMap.mem_ker,chart_kernel]
  rfl

theorem integral_onto : Function.Surjective (integral p) := by
  intro u
  obtain ⟨f,hf⟩ := chart_surjective u.val
  have hu := u.property
  change u.val ∈ (augmentation (ZMod p) p)^1 at hu
  rw [pow_one,←mass_kernel,←hf,mass_chart] at hu
  choose g hg using fun i => ZMod.intCast_surjective (f i)
  let d := total g
  have hd : (d:ZMod p)=0 := by
    change ((∑ i, g i : ℤ):ZMod p)=0
    simpa only [Int.cast_sum,hg] using hu
  let v := g-Pi.single (0 : Plane p) d
  have hv : total v=0 := by
    rw [show v=g-Pi.single (0:Plane p) d from rfl,map_sub]
    simp [total,d,Pi.single_apply]
  refine ⟨⟨v,hv⟩,Subtype.ext ?_⟩
  have he : (fun i => (v i:ZMod p)) = f := by
    funext i
    simp [v,Pi.single_apply,hg,hd,apply_ite]
  change chart (ZMod p) p (fun i => (v i:ZMod p)) = u.val
  rw [he,hf]

theorem integral_difference (v w : DivZero (Plane p))
    (h : ∀ i, w.val i=v.val (i-(1,0))-v.val i) :
    integral p w=T (ZMod p) p (integral p v) := by
  apply Subtype.ext
  change chart (ZMod p) p (fun i => (w.val i:ZMod p)) =
    xGen (ZMod p) p * chart (ZMod p) p (fun i => (v.val i:ZMod p))
  rw [←chart_difference]
  congr 1
  funext i
  rw [h,Int.cast_sub]
  rfl

theorem integral_base (g : Plane p → ℤ) :
    (fun i => (base p g i : ZMod p)) = lap (ZMod p) p (fun i => (g i:ZMod p)) := by
  funext i
  simp [base,lap]

/-- Integral lifting of the exact kernel statement, before restricting
the p-fold multiples to degree zero. -/
theorem integral_relations (v : DivZero (Plane p)) :
    integral p v=0 ↔ ∃ g r : Plane p → ℤ, v.val=base p g + p • r := by
  rw [integral_zero_iff]
  constructor
  · rintro ⟨q,hq⟩
    choose g hg using fun i => ZMod.intCast_surjective (q i)
    have h (i : Plane p) : (p:ℤ) ∣ v.val i - base p g i := by
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]
      have he := integral_base g
      simp only [hg,hq] at he
      exact sub_eq_zero.mpr (congrFun he i).symm
    choose r hr using h
    refine ⟨g,r,?_⟩
    funext i
    change v.val i=base p g i + p • r i
    rw [nsmul_eq_mul,←hr]; abel
  · rintro ⟨g,r,he⟩
    exact ⟨fun i => (g i:ZMod p),by rw [←integral_base,he]; funext i; simp [nsmul_eq_mul]⟩

end
end Heisenberg.GraphPresentation
