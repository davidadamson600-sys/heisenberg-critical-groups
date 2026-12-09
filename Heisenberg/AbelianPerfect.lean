import Heisenberg.AbelianQuotient

namespace Heisenberg.AbelianPairing

open GraphPresentation InversePairing
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

private theorem weak_coisotropic (hp : 5≤p)
    (P : Weak p ≃ₗ[ZMod p] (Weak p →ₗ[ZMod p] ZMod p))
    (hinv : ∀ x y, P (x+weakShift p x) (y+weakShift p y)=P x y)
    (t : ZMod p) (hc : ¬ (p=5 ∧ Exceptional t)) :
    ∃ H : Submodule (ZMod p) (Weak p),
      (∀ u, (∀ h ∈ H, P u h=0) → u ∈ H) ∧
      ∀ h ∈ H, ∃ v : Div p, integral p ((difference p ^ (liftDegree t-1)) v) = h.val := by
  let j := liftDegree t - firstDegree p
  obtain ⟨hd,hn,hk⟩ := weak_profile hp
  have hl : firstDegree p ≤ liftDegree t := le_max_left _ _
  have hu := (Branches.first_bounds hp).2
  have hi : 2*liftDegree t ≤ p+firstDegree p :=
    le_of_not_gt (mt (coisotropic_range hp t).mp hc)
  have hj : 2*j≤p-firstDegree p := by unfold j; omega
  refine ⟨LinearMap.range (weakShift p ^ j),
    AbelianShift.coisotropic_difference _ P hinv _ hn hd hk _ hj,?_⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨z,hz⟩ := u.property
  obtain ⟨v,rfl⟩ := integral_onto z
  refine ⟨v,?_⟩
  rw [weakShift_pow,←hz,integral_power]
  let S := T (ZMod p) p
  change _ = (S^j * S^(m₃ p/2)) (integral p v)
  rw [←pow_add,show j+m₃ p/2=liftDegree t-1 by
    change m₃ p/2+1≤liftDegree t at hl
    change liftDegree t - (m₃ p/2+1) + m₃ p/2=liftDegree t-1
    omega]

/-- The actual inverse on the top nullspace gives a perfect symmetric
form on the indicated augmentation subspace over the prime field. -/
theorem weak_perfect (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) :
    ∃ P : Weak p ≃ₗ[ZMod p] (Weak p →ₗ[ZMod p] ZMod p),
      ∀ v w : Div p, ∀ hv : integral p v ∈ Weak p, ∀ hw : integral p w ∈ Weak p,
        Reduces ((p:K)*basePairing (values v) (values w)) (P ⟨_,hv⟩ ⟨_,hw⟩) := by
  obtain ⟨_,N,hN,_⟩ := base_top_quotient hp ψ hψ
  have he (v : Div p) : v ∈ N ↔ integral p v ∈ Weak p :=
    (hN v).trans (weak_iff hp ψ hψ v)
  let q : N →ₗ[ℤ] Weak p := (integral p).comp N.subtype |>.codRestrict
    ((Weak p).restrictScalars ℤ) (fun v => (he v.val).mp v.property)
  have hq : Function.Surjective q := by
    intro u
    obtain ⟨v,hv⟩ := integral_onto u.val
    exact ⟨⟨v,(he v).mpr (by rw [hv]; exact u.property)⟩,Subtype.ext hv⟩
  let B (x y : N) := (p:K)*basePairing (values x.val) (values y.val)
  have hs (x y : N) : B x y=B y x := by unfold B; rw [base_symm hp]
  have ha (x y z : N) : B (x+y) z=B x z+B y z := by
    change (p:K)*basePairing (values (x.val+y.val)) (values z.val)=_
    rw [base_add,mul_add]
  have hi (x y : N) : ∃ a : ZMod p, Reduces (B x y) a := by
    apply Reduces.div_prime
    have h := (hN y.val).mp y.property x.val
    simpa only [B,scaledBase,pow_two,mul_assoc] using h
  have hr (x : N) : (∀ y : N, Reduces (B y x) (0:ZMod p)) ↔ q x=0 := by
    have hx : TopNull K x.val := (hN x.val).mp x.property
    rw [←Subtype.coe_inj]
    change _ ↔ integral p x.val=0
    rw [←middle_iff hp ψ hψ x.val hx]
    exact ⟨fun h v hv => h ⟨v,(hN v).mpr hv⟩,fun h y => h y.val ((hN _).mp y.property)⟩
  obtain ⟨P,hP⟩ := perfect_descent q hq B hs ha hi hr
  exact ⟨P,fun v w hv hw => hP ⟨v,(he v).mpr hv⟩ ⟨w,(he w).mpr hw⟩⟩

/-- The abelian term needed to split the second pairing, including its
coisotropic subspace and explicit integral difference lifts. -/
theorem weak_pairing (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) :
    ∃ P : Weak p ≃ₗ[ZMod p] (Weak p →ₗ[ZMod p] ZMod p),
      (∀ x y, P x y=P y x) ∧
      (∀ v w : Div p, ∀ hv : integral p v ∈ Weak p, ∀ hw : integral p w ∈ Weak p,
        Reduces ((p:K)*basePairing (values v) (values w)) (P ⟨_,hv⟩ ⟨_,hw⟩)) ∧
      (∀ t : ZMod p, ¬ (p=5 ∧ Exceptional t) →
        ∃ H : Submodule (ZMod p) (Weak p),
          (∀ u, (∀ h ∈ H, P u h=0) → u ∈ H) ∧
          ∀ h ∈ H, ∃ v : Div p, integral p ((difference p ^ (liftDegree t-1)) v) = h.val) := by
  obtain ⟨P,hP⟩ := weak_perfect hp ψ hψ
  have rep (x : Weak p) : ∃ v : Div p, ∃ hv : integral p v ∈ Weak p,
      (⟨_,hv⟩ : Weak p)=x := by
    obtain ⟨v,hv⟩ := integral_onto x.val
    exact ⟨v,by rw [hv]; exact x.property,Subtype.ext hv⟩
  refine ⟨P,?_,hP,weak_coisotropic hp P ?_⟩
  · intro x y
    obtain ⟨v,hv,rfl⟩ := rep x
    obtain ⟨w,hw,rfl⟩ := rep y
    apply (hP v w hv hw).unique
    rw [base_symm hp]
    exact hP w v hw hv
  have shift (v : Div p) (hv : integral p v ∈ Weak p) :
      integral p (horizontal p v) =
        ((⟨_,hv⟩ : Weak p) + weakShift p ⟨_,hv⟩).val := by
    have h := integral_difference v (difference p v) (fun _ => rfl)
    change integral p (horizontal p v-v) = _ at h
    rw [map_sub] at h
    change _ = integral p v + T (ZMod p) p (integral p v)
    rw [←h,add_sub_cancel]
  intro x y
  obtain ⟨v,hv,rfl⟩ := rep x
  obtain ⟨w,hw,rfl⟩ := rep y
  have hx : integral p (horizontal p v) ∈ Weak p := by rw [shift v hv]; exact Subtype.property _
  have hy : integral p (horizontal p w) ∈ Weak p := by rw [shift w hw]; exact Subtype.property _
  rw [←show (⟨_,hx⟩ : Weak p)=_ from Subtype.ext (shift v hv),
    ←show (⟨_,hy⟩ : Weak p)=_ from Subtype.ext (shift w hw)]
  apply (hP _ _ hx hy).unique
  rw [base_shift hp]
  exact hP v w hv hw

end
end Heisenberg.AbelianPairing
