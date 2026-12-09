import Heisenberg.AbelianSum
import Heisenberg.AbelianDifference

namespace Heisenberg.AbelianPairing

open InversePairing

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

private def axisMatrix (r s : ℕ → ZMod p) : Matrix (Index 5) (Index 5) (ZMod p) :=
  fun i j => if i.1=j.1 then (if i.1 then s else r) (i.2.val+j.2.val) else 0

theorem axis_moment (a b : ZMod p) (hn : a≠b) (c : Div p) (i : Index 5) :
    moment (axes a b hn) c i =
      if i.1 then mom c (1,b) i.2.val else mom c (1,a) i.2.val := by
  rw [←numerator_moment]
  cases h : i.1 <;> simp [mom,coeffAt,numerator_coeff,coord,axes]

private theorem axes_first_zero (a b : ZMod p) (hn : a≠b) (c : Div p)
    (hc : ∀ u : Bool, moment (axes a b hn) c (u,(0:Fin 5))=0) :
    firstX c=0 ∧ firstY c=0 := by
  have ha : firstX c+a*firstY c=0 := by simpa [axis_moment,mom_first] using hc false
  have hb : firstX c+b*firstY c=0 := by simpa [axis_moment,mom_first] using hc true
  have hy := (mul_eq_zero.mp (show (a-b)*firstY c=0 by linear_combination ha-hb)).resolve_left
    (sub_ne_zero.mpr hn)
  exact ⟨by simpa [hy] using ha,hy⟩

private theorem axis_product (a b : ZMod p) (hn : a≠b) (v w : Div p) (r s : ℕ → ZMod p) :
    (∑ j, moment (axes a b hn) v j *
      (axisMatrix r s).mulVec (moment (axes a b hn) w) j) =
    (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, mom v (1,a) i*mom w (1,a) j*r (i+j)) +
    (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, mom v (1,b) i*mom w (1,b) j*s (i+j)) := by
  have ht (u : Bool) (i : Fin 5) :
      (axisMatrix r s).mulVec (moment (axes a b hn) w) (u,i) =
      ∑ j : Fin 5, (if u then s else r) (i.val+j.val) * moment (axes a b hn) w (u,j) := by
    cases u <;> simp [Matrix.mulVec,dotProduct,axisMatrix,Fintype.sum_prod_type,Fintype.sum_bool,Index]
  change (∑ j : Bool × Fin 5, _) = _
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [ht,axis_moment,if_true,Bool.false_eq_true,if_false,Finset.mul_sum]
  simp_rw [←Fin.sum_univ_eq_sum_range]
  simp only [mul_assoc,mul_left_comm,mul_comm,add_comm]

/-- A perturbation involving arbitrary first moments leaves the two Hankel
blocks nonsingular. Degree-five test divisors first force both linear moments
to vanish. The remaining tests can then ignore the ordinary part entirely. -/
private theorem perturbed_radical (hp : 5<p) (a b : ZMod p) (hn : a≠b)
    (r s : ℕ → ZMod p) (hr : r 4≠0) (hs : s 4≠0)
    (hr' : ∀ i, 5 ≤ i → r i=0) (hs' : ∀ i, 5 ≤ i → s i=0) (w : Div p) :
    (∀ v : Div p, ordinaryForm v w/2 +
      (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, mom v (1,a) i*mom w (1,a) j*r (i+j)) +
      (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, mom v (1,b) i*mom w (1,b) j*s (i+j)) = 0) ↔
    moment (d:=5) (axes a b hn) w=0 := by
  let e := axes a b hn
  have he : e 0=0 := by simp [e,axes]
  let T := axisMatrix r s
  have hz (i j : Index 5) (h : 5-1 < i.2.val+j.2.val) : T i j=0 := by
    cases h₀ : i.1 <;> simp [T,axisMatrix,h₀,hr' _ (show 5 ≤ i.2.val+j.2.val by omega),hs' _ (show 5 ≤ i.2.val+j.2.val by omega)]
  have hx (i j : Index 5) (_ : i.2.val+j.2.val=5-1) (h : i.1≠j.1) : T i j=0 := by
    simp [T,axisMatrix,h]
  have htop (i j : Index 5) (h : i.2.val+j.2.val=5-1) (hij : i.1=j.1) : T i j≠0 := by
    simp only [T,axisMatrix,if_pos hij,h]
    cases i.1 <;> simp [hr,hs]
  have hinj := split_nondegenerate T hz hx htop
  have hrank := moment_radical hp e he T hinj w
  simp_rw [add_assoc,←axis_product a b hn _ _ r s]
  constructor
  · intro hall
    have low (u : Bool) : moment e w (u,(0:Fin 5))=0 := by
      let k : Index 5 := (u,4)
      let j : Index 5 := (u,0)
      obtain ⟨v,hv⟩ := divisor_moments_surjective hp e he (Pi.single k 1)
      obtain ⟨h₁,h₂⟩ := axes_first_zero a b hn v (by
        intro x
        rw [show axes a b hn=e from rfl,hv]
        simp [Pi.single_apply,k])
      have ht := hall v
      rw [ordinary_left_zero v w h₁ h₂,zero_div,zero_add] at ht
      change (∑ i, moment e v i * T.mulVec (moment e w) i)=0 at ht
      rw [hv] at ht
      have heq : T.mulVec (moment e w) k=0 := by simpa [Pi.single_apply,ite_mul] using ht
      have hj : T.mulVec (moment e w) k = T k j * moment e w j := by
        change (∑ i, T k i * moment e w i) = _
        apply Finset.sum_eq_single j
        · intro i _ hi
          have he : T k i=0 := by
            by_cases h : i.2.val=0
            · apply hx
              · rw [h]; rfl
              · intro hc
                exact hi (Prod.ext hc.symm (Fin.ext h))
            · apply hz
              simp only [k]
              omega
          rw [he,zero_mul]
        · simp
      rw [hj] at heq
      exact (mul_eq_zero.mp heq).resolve_left (htop k j rfl rfl)
    obtain ⟨hX,hY⟩ := axes_first_zero a b hn w low
    apply hrank.mp
    intro v
    simpa only [ordinary_right_zero v w hX hY,zero_div,zero_add] using hall v
  · intro hm v
    obtain ⟨hX,hY⟩ := axes_first_zero a b hn w (fun _ => congrFun hm _)
    rw [ordinary_right_zero v w hX hY,zero_div,zero_add]
    exact hrank.mpr hm v

private theorem order_six (a : ZMod p) (ha : Isotropic a) : Q (1,a)=0 := by
  unfold Isotropic at ha
  simp only [Q]
  linear_combination ha

/-- The first-layer reduction of the entire two-dimensional Fourier sum,
including its radical. No nonvanishing hypothesis on a trace coefficient is
required: the coefficients come from the inverse eigenvalue orbits. -/
theorem orbit_sum_rank (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) :
    ∃ e : Plane p ≃ Plane p, e 0=0 ∧ Compatible e ∧
      Function.Surjective (moment (d:=m₃ p/2) e) ∧
      (∀ v w : Div p, ∃ u : ZMod p, Reduces (∑ z, term ψ v w z) u) ∧
      (∀ w : Div p, (∀ v : Div p, Reduces (∑ z, term ψ v w z) (0 : ZMod p)) ↔
        moment (d:=m₃ p/2) e w=0) ∧
      (∀ w : Div p, moment (d:=m₃ p/2) e w=0 → firstX w=0 ∧ firstY w=0) := by
  by_cases h : p%3=1
  · have hg : m₃ p/2 = 5 := by simp [m₃,topMultiplicity,h]
    rw [hg]
    obtain ⟨a,b,hn,ha,hb,hsurj⟩ := ten_moments hp h
    have h₅ : 5<p := by omega
    obtain ⟨r,hr,hr',_,hR⟩ := direction_reduction hp ψ hψ (1,a) (by simp) 5 hp
      (if_pos (order_six a ha))
    obtain ⟨s,hs,hs',_,hS⟩ := direction_reduction hp ψ hψ (1,b) (by simp) 5 hp
      (if_pos (order_six b hb))
    have hred (v w : Div p) := ((ordinary_reduction hp ψ hψ v w).add (hR v w)).add (hS v w)
    refine ⟨axes a b hn,by simp [axes],compatible_axes a b hn,hsurj,?_,?_,?_⟩
    · intro v w
      rw [split_sum ψ v w a b ha hb hn]
      exact ⟨_,hred v w⟩
    · intro w
      rw [←perturbed_radical h₅ a b hn r s hr hs hr' hs' w]
      simp_rw [split_sum ψ _ _ a b ha hb hn]
      constructor
      · exact fun hall v => (hred v w).unique (hall v)
      · intro hall v
        exact (hall v) ▸ hred v w
    · intro w hw
      exact axes_first_zero a b hn w (fun _ => congrFun hw _)
  · have h₃ : p%3=2 := by
      have hn : p%3≠0 := by
        intro hz
        have hd := (Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.dvd_of_mod_eq_zero hz)
        omega
      omega
    have hg : m₃ p/2=1 := by simp [m₃,topMultiplicity,h₃]
    rw [hg]
    refine ⟨Equiv.refl _,rfl,compatible_refl,divisor_moments_surjective (by omega) _ rfl,?_,?_,?_⟩
    · intro v w
      rw [anisotropic_sum hp h]
      exact ⟨_,ordinary_reduction hp ψ hψ v w⟩
    · intro w
      rw [←ordinary_radical hp h w]
      simp_rw [anisotropic_sum hp h]
      constructor
      · exact fun hall v => (ordinary_reduction hp ψ hψ v w).unique (hall v)
      · intro hall v
        exact (hall v) ▸ ordinary_reduction hp ψ hψ v w
    · intro w hw
      exact ⟨(moment_refl w (false,0)).symm.trans (congrFun hw _),
        (moment_refl w (true,0)).symm.trans (congrFun hw _)⟩

/-- The actual inverse pairing of the unsigned, pinned abelian Laplacian times p². -/
noncomputable def scaledBase (K : Type*) [Field K] (v w : Div p) : K :=
  (p:K)^2 * basePairing (values v) (values w)

theorem base_rank_data (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) :
    ∃ e : Plane p ≃ Plane p, e 0=0 ∧ Compatible e ∧
      Function.Surjective (moment (d:=m₃ p/2) e) ∧
      (∀ v w : Div p, ∃ u : ZMod p, Reduces (scaledBase K v w) u) ∧
      (∀ w : Div p, (∀ v : Div p, Reduces (scaledBase K v w) (0 : ZMod p)) ↔
        moment (d:=m₃ p/2) e w=0) ∧
      (∀ w : Div p, moment (d:=m₃ p/2) e w=0 → firstX w=0 ∧ firstY w=0) := by
  obtain ⟨e,he,hcomp,hs,hi,hr,hxy⟩ := orbit_sum_rank hp ψ hψ
  have formula (v w : Div p) : ∑ z, term ψ v w z = -(scaledBase K (reverse v) w) :=
    plane_inverse_formula hp ψ hψ v w
  refine ⟨e,he,hcomp,hs,?_,?_,hxy⟩
  · intro v w
    obtain ⟨u,hu⟩ := hi (reverse v) w
    rw [formula,reverse_reverse] at hu
    exact ⟨-u,by simpa only [neg_neg] using hu.neg⟩
  · intro w
    rw [←hr w]
    constructor
    · intro h v
      rw [formula]
      simpa using (h (reverse v)).neg
    · intro h v
      have hv := h (reverse v)
      rw [formula,reverse_reverse] at hv
      simpa using hv.neg

private def momentsLinear {d : ℕ} (e : Plane p ≃ Plane p) :
    Div p →ₗ[ℤ] (Index d → ZMod p) where
  toFun := moment e
  map_add' c v := by ext j; simp [moment,add_mul,Finset.sum_add_distrib]
  map_smul' n c := by ext j; simp [moment,zsmul_eq_mul,Finset.mul_sum,mul_assoc]

/-- The actual integer divisor lattice modulo the radical of p² times the
abelian inverse has exactly two or ten independent residue coordinates. -/
theorem base_top_quotient (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) :
    (∀ v w : Div p, ∃ u : ZMod p, Reduces (scaledBase K v w) u) ∧
    ∃ N : Submodule ℤ (Div p),
      (∀ w : Div p, w ∈ N ↔ ∀ v : Div p, Reduces (scaledBase K v w) (0 : ZMod p)) ∧
      (∀ w : Div p, w ∈ N → firstX w=0 ∧ firstY w=0) ∧
      Nonempty (((Div p) ⧸ N) ≃+ (Fin (m₃ p) → ZMod p)) := by
  obtain ⟨e,_,_,hs,hi,hr,hxy⟩ := base_rank_data hp ψ hψ
  let f := momentsLinear (d:=m₃ p/2) e
  have hc : Fintype.card (Index (m₃ p/2)) = Fintype.card (Fin (m₃ p)) := by
    simp only [Index,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,m₃,topMultiplicity]
    split <;> decide
  let E := Fintype.equivOfCardEq hc
  exact ⟨hi, LinearMap.ker f,fun w => (hr w).symm,hxy,
    ⟨(f.quotKerEquivOfSurjective hs).toAddEquiv.trans
      (AddEquiv.arrowCongr E (AddEquiv.refl _))⟩⟩

def TopNull (K : Type*) [Field K] (w : Div p) : Prop :=
  ∀ v : Div p, Reduces (scaledBase K v w) (0:ZMod p)

/-- The actual horizontal difference power belongs to the top radical.
This description needs no splitting field for the residue algebra. -/
theorem difference_top_null (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) (w : Div p) :
    TopNull K ((difference p ^ (m₃ p/2)) w) := by
  obtain ⟨e,_,he,_,_,hr,_⟩ := base_rank_data hp ψ hψ
  have hd : m₃ p/2 < p := by
    unfold m₃ topMultiplicity
    split <;> omega
  exact (hr _).mpr (moment_vanish hd e he w)

private def shiftPlane (q : ZMod p → ZMod p → K) (x y : ZMod p) := q (x-1) y

omit [CharZero K] in
private theorem shift_values (v : Div p) :
    values (K:=K) (horizontal p v)=shiftPlane (values v) := by
  funext x y
  change (v.val ((x,y)-(1,0)):K)=(v.val (x-1,y):K)
  simp

omit [CharZero K] in
private theorem shift_laplacian (q : ZMod p → ZMod p → K) :
    baseLap (shiftPlane q)=shiftPlane (baseLap q) := by
  funext x y
  simp [baseLap,shiftPlane]

/-- Simultaneous translation preserves the actual pinned inverse pairing.
The two translated potentials differ by a constant, killed by the first input. -/
theorem base_shift (hp : 5≤p) (v w : Div p) :
    basePairing (values (K:=K) (horizontal p v)) (values (horizontal p w)) =
      basePairing (values v) (values w) := by
  let q := basePotential (values (K:=K) w)
  let r := basePotential (values (K:=K) (horizontal p w))
  have he : baseLap r = baseLap (shiftPlane q) := by
    rw [shift_laplacian,show baseLap q = values w from
      (abelian_inverse_spec hp _ (values_sum w)).2,←shift_values]
    exact (abelian_inverse_spec hp _ (values_sum _)).2
  let b := r 0 0 - shiftPlane q 0 0
  have hc (x y) : r x y = shiftPlane q x y + b := by
    have h := base_uniqueness hp he x y
    dsimp [b]
    linear_combination h
  change (∑ x, ∑ y, values (horizontal p v) x y * r x y) = _
  simp only [hc,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,values_sum,zero_mul,add_zero]
  rw [shift_values]
  simpa only [basePairing,shiftPlane,q,sub_eq_add_neg,Equiv.coe_addRight] using
    Equiv.sum_comp (Equiv.addRight (-1:ZMod p)) (fun x => ∑ y, values (K:=K) v x y*q x y)

theorem horizontal_top_null (hp : 5≤p) (w : Div p) :
    TopNull K (horizontal p w) ↔ TopNull K w := by
  constructor
  · intro h v
    simpa only [scaledBase,base_shift hp] using h (horizontal p v)
  · intro h v
    obtain ⟨u,rfl⟩ := (horizontal p).surjective v
    simpa only [scaledBase,base_shift hp] using h u

end Heisenberg.AbelianPairing
