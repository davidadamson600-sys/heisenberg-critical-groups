import Heisenberg.AbelianWeak
import Heisenberg.AbelianBridge
import Heisenberg.IntegralCoordinates

namespace Heisenberg.AbelianPairing

open GraphPresentation
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

theorem integral_power (j : ℕ) (v : Div p) :
    integral p ((difference p ^ j) v) = (T (ZMod p) p ^ j) (integral p v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ' (T (ZMod p) p)]
    change integral p (difference p ((difference p ^ j) v)) = T (ZMod p) p _
    rw [←ih]
    exact integral_difference _ _ fun _ => rfl

/-- Identify the top radical in the original graph presentation, using the
surjectivity of the moment coordinates and exact dimensions of the shifts. -/
theorem weak_iff (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) (w : Div p) :
    TopNull K w ↔ integral p w ∈ Weak p := by
  obtain ⟨_,N,hN,_,⟨e⟩⟩ := base_top_quotient hp ψ hψ
  let f := e.toAddMonoidHom.toIntLinearMap.comp N.mkQ
  have hf : Function.Surjective f := e.surjective.comp N.mkQ_surjective
  have h0 (v : Div p) : f v=0 ↔ TopNull K v := by
    change e (N.mkQ v)=0 ↔ _
    rw [EmbeddingLike.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hN v
  have hl (v : Div p) (hv : integral p v=0) : f v=0 := by
    rw [h0]
    exact relations_top_null hp ψ hψ v
      ((plane_relation_iff v).mp ((integral_zero_iff v).mp hv))
  obtain ⟨g,hg⟩ := factor_add (p:=p) (integral p) integral_onto f hl
  have hs : Function.Surjective g := by
    intro u
    obtain ⟨v,rfl⟩ := hf u
    exact ⟨_,hg v⟩
  have hk : Weak p ≤ LinearMap.ker g := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := integral_onto v
    rw [LinearMap.mem_ker,←integral_power,hg,h0]
    exact difference_top_null hp ψ hψ x
  have he : Weak p = LinearMap.ker g := by
    apply Submodule.eq_of_le_of_finrank_eq hk
    have ht := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_pi,Fintype.card_fin,
      (horizontal_profile (k:=ZMod p) hp).1] at ht
    rw [weak_dim hp,show 2*p-2=2*(p-1) by omega,←ht,Nat.add_sub_cancel_left]
  rw [he,LinearMap.mem_ker,hg,h0]

/-- The integral relation kernel is exactly the middle radical, with both
pairing arguments restricted to the actual top radical. -/
theorem middle_iff (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (w : Div p) (hw : TopNull K w) :
    (∀ v : Div p, TopNull K v → Reduces ((p:K) *
      InversePairing.basePairing (values v) (values w)) (0:ZMod p)) ↔ integral p w=0 := by
  rw [base_middle_radical hp ψ hψ w hw,integral_zero_iff,plane_relation_iff]

end
end Heisenberg.AbelianPairing
