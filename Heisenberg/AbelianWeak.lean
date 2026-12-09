import Heisenberg.AbelianDescent
import Heisenberg.AbelianShift
import Heisenberg.HorizontalRank

namespace Heisenberg.AbelianPairing

open GraphPresentation LinearMap
noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- Horizontal differences defining the source of the second abelian form.
This is over the original residue field even for nonsplit primes. -/
abbrev Weak (p : ℕ) [Fact p.Prime] :=
  LinearMap.range (GraphPresentation.T (ZMod p) p ^ (m₃ p/2))

scoped instance finiteAug (p : ℕ) [Fact p.Prime] :
    FiniteDimensional (ZMod p) (Aug (ZMod p) p) := by
  letI : FiniteDimensional (ZMod p) (Branches.A (ZMod p) p) :=
    .of_surjective (chart (ZMod p) p) chart_surjective
  exact inferInstanceAs (FiniteDimensional (ZMod p)
    ↥(Branches.part (ZMod p) (Branches.augmentation (ZMod p) p) 1))

theorem weak_dim (hp : 5≤p) : Module.finrank (ZMod p) (Weak p) = 2*p-2-m₃ p := by
  have h := (Branches.first_bounds hp).2
  change m₃ p/2+1≤p at h
  rw [Weak,horizontal_rank hp h]
  unfold m₃ topMultiplicity
  split <;> omega

/-- Restrict horizontal differencing to its d-th image. -/
def weakShift (p : ℕ) [Fact p.Prime] : Module.End (ZMod p) (Weak p) :=
  (T (ZMod p) p).restrict (p:=Weak p) (by
    rintro _ ⟨x,rfl⟩
    refine ⟨T (ZMod p) p x,?_⟩
    let S := T (ZMod p) p
    change ((S^(m₃ p/2))*S) x = (S*(S^(m₃ p/2))) x
    rw [←pow_succ,←pow_succ'])

theorem weakShift_pow (j : ℕ) (u : Weak p) :
    ((weakShift p ^ j) u).val = (T (ZMod p) p ^ j) u.val := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ' (T (ZMod p) p)]
    change T (ZMod p) p (((weakShift p)^j) u).val = _
    rw [ih]
    rfl

theorem weak_profile (hp : 5≤p) :
    Module.finrank (ZMod p) (Weak p)=2*(p-firstDegree p) ∧
    weakShift p ^ (p-firstDegree p) = 0 ∧
    Module.finrank (ZMod p) (LinearMap.ker (weakShift p)) ≤ 2 := by
  let S := T (ZMod p) p
  obtain ⟨_,hn,hk⟩ := horizontal_profile (k:=ZMod p) hp
  have hd := (Branches.first_bounds hp).2
  change m₃ p/2+1≤p at hd
  refine ⟨?_,?_,?_⟩
  · rw [Weak,horizontal_rank hp hd]
    change 2*(p-(1+m₃ p/2))=2*(p-(m₃ p/2+1))
    rw [Nat.add_comm 1]
  · apply LinearMap.ext
    intro u
    apply Subtype.ext
    rw [weakShift_pow]
    obtain ⟨v,hv⟩ := u.property
    rw [←hv]
    change (S^(p-firstDegree p)*S^(m₃ p/2)) v=0
    rw [←pow_add,show p-firstDegree p + m₃ p/2=p-1 from by
      change p-(m₃ p/2+1)+m₃ p/2=p-1; omega]
    exact DFunLike.congr_fun hn v
  · let g := (Weak p).subtype.comp (LinearMap.ker (weakShift p)).subtype
    have hg : Function.Injective g := fun x y h => Subtype.ext (Subtype.ext h)
    have hker : LinearMap.range g ≤ LinearMap.ker S := by
      rintro _ ⟨v,rfl⟩
      exact congrArg Subtype.val (show weakShift p v.val=0 from v.property)
    rw [(LinearEquiv.ofInjective g hg).finrank_eq]
    exact (Submodule.finrank_mono hker).trans hk.le

end
end Heisenberg.AbelianPairing
