import Heisenberg.AbelianFourier

namespace Heisenberg.AbelianPairing

open CyclotomicTrace

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K]

noncomputable def ordinaryPart (ψ : AddChar (ZMod p) K) (v w : Div p) :=
  ∑ z, if Q z=0 then 0 else term ψ v w z

noncomputable def ordinaryForm (v w : Div p) :=
  ∑ z, mom v z 0 * mom w z 0 / Q z

noncomputable def firstX (v : Div p) := mom v (1,0) 0
noncomputable def firstY (v : Div p) := mom v (0,1) 0

theorem mom_first (v : Div p) (z : Plane p) :
    mom v z 0 = z.1*firstX v + z.2*firstY v := by
  simp only [firstX,firstY,mom,coeffAt,numerator_coeff,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    Nat.zero_add,Nat.choose_one_right,ZMod.natCast_zmod_val,coord,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  ring

omit [CharZero K] in
private theorem sum_ordinary_orbits (ψ : AddChar (ZMod p) K) (v w : Div p) :
    (∑ z, if Q z=0 then 0 else direction ψ v w z) = ((p:K)-1)*ordinaryPart ψ v w := by
  let F (z : Plane p) := if Q z=0 then 0 else term ψ v w z
  have ht (z : Plane p) : (if Q z=0 then 0 else direction ψ v w z) =
      ∑ u ∈ Finset.univ.erase (0:ZMod p), F (u*z.1,u*z.2) := by
    have hQ (u : ZMod p) (hu : u≠0) : Q (u*z.1,u*z.2)=0 ↔ Q z=0 := by
      rw [show Q (u*z.1,u*z.2) = u^2*Q z by simp only [Q]; ring]
      exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ hu))
    by_cases h : Q z=0
    · rw [if_pos h]
      symm
      apply Finset.sum_eq_zero
      intro u hu
      exact if_pos ((hQ u (Finset.mem_erase.mp hu).1).mpr h)
    · rw [if_neg h]
      apply Finset.sum_congr rfl
      intro u hu
      exact (if_neg (mt (hQ u (Finset.mem_erase.mp hu).1).mp h)).symm
  simp_rw [ht]
  rw [Finset.sum_comm]
  have hi : ∀ u ∈ Finset.univ.erase (0:ZMod p),
      (∑ z : Plane p, F (u*z.1,u*z.2))=ordinaryPart ψ v w := by
    intro u hu
    let e := Equiv.mulLeft₀ u (Finset.mem_erase.mp hu).1
    exact Equiv.sum_comp (Equiv.prodCongr e e) F
  rw [Finset.sum_congr rfl hi]
  simp [Finset.card_erase_of_mem, nsmul_eq_mul,Nat.cast_sub (Fact.out : p.Prime).one_le]

/-- Actual sum of the nonisotropic directions on the p-integral lattice. -/
theorem ordinary_reduction (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) (v w : Div p) :
    Reduces (ordinaryPart ψ v w) (ordinaryForm v w/2) := by
  have hd (z : Plane p) : Reduces (if Q z=0 then 0 else direction ψ v w z)
      (-(mom v z 0*mom w z 0 / Q z)/2) := by
    by_cases hQ : Q z=0
    · simpa [hQ] using (Reduces.zero (p:=p) (K:=K))
    have hz : z≠0 := by rintro rfl; simp [Q] at hQ
    obtain ⟨r,_,_,hr,h⟩ := direction_reduction hp ψ hψ z hz 1 (by omega) (if_neg hQ)
    have h' := h v w
    rw [if_neg hQ]
    simp only [Finset.sum_range_one,zero_add,hr hQ] at h'
    convert h' using 1
    ring
  have hh := Reduces.sum (Finset.univ : Finset (Plane p)) (fun i _ => hd i)
  rw [sum_ordinary_orbits,←Finset.sum_div,Finset.sum_neg_distrib] at hh
  let n : ℤ := (p:ℤ)-1
  have hn : (n:ZMod p)≠0 := by simp [n]
  have he : (n:K)= (p:K)-1 := by simp [n]
  rw [← he] at hh
  simpa [n,ordinaryForm,div_neg,neg_div] using Reduces.unscale hn hh

theorem ordinary_form_eq (v w : Div p) :
    ordinaryForm v w =
      firstX v * (ordinaryA p*firstX w + ordinaryB p*firstY w) +
      firstY v * (ordinaryB p*firstX w + ordinaryC p*firstY w) := by
  unfold ordinaryForm ordinaryA ordinaryB ordinaryC
  simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [mom_first v z,mom_first w z]
  ring

theorem ordinary_left_zero (v w : Div p) (hx : firstX v=0) (hy : firstY v=0) :
    ordinaryForm v w = 0 := by simp [ordinary_form_eq,hx,hy]

theorem ordinary_right_zero (v w : Div p) (hx : firstX w=0) (hy : firstY w=0) :
    ordinaryForm v w = 0 := by simp [ordinary_form_eq,hx,hy]

theorem moment_refl (v : Div p) (j : Index 1) :
    moment (Equiv.refl _) v j = if j.1 then firstY v else firstX v := by
  rw [←numerator_moment]
  have h0 := Fin.eq_zero j.2
  cases b : j.1 <;> simp [h0,firstX,firstY,mom,coeffAt,numerator_coeff,coord]

theorem ordinary_radical (hp : 5≤p) (h : p%3≠1) (w : Div p) :
    (∀ v : Div p, ordinaryForm v w/2 = 0) ↔ moment (d:=1) (Equiv.refl _) w=0 := by
  have hx (v : Div p) : moment (Equiv.refl _) v (false,(0:Fin 1))=firstX v := moment_refl _ _
  have hy (v : Div p) : moment (Equiv.refl _) v (true,(0:Fin 1))=firstY v := moment_refl _ _
  constructor
  · intro hall
    have lift := divisor_moments_surjective (p:=p) (d:=1) (by omega) (Equiv.refl _) rfl
    obtain ⟨v,hv⟩ := lift (fun j => if j.1 then 0 else 1)
    obtain ⟨u,hu⟩ := lift (fun j => if j.1 then 1 else 0)
    have h₁ := (div_eq_zero_iff.mp (hall v)).resolve_right (two_ne hp)
    have h₂ := (div_eq_zero_iff.mp (hall u)).resolve_right (two_ne hp)
    simp only [ordinary_form_eq,←hx v,←hy v,hv,←hx u,←hy u,hu,Bool.false_eq_true,
      if_false,if_true,zero_mul,one_mul,add_zero,zero_add] at h₁ h₂
    obtain ⟨hX,hY⟩ := ordinary_perfect hp (anisotropic_of_mod hp h) _ _ h₁ h₂
    funext j
    simp [moment_refl,hX,hY]
  · intro he v
    have hX : firstX w=0 := (hx w).symm.trans (congrFun he _)
    have hY : firstY w=0 := (hy w).symm.trans (congrFun he _)
    rw [ordinary_right_zero v w hX hY,zero_div]

omit [CharZero K] in
theorem anisotropic_sum (hp : 5≤p) (h : p%3≠1) (ψ : AddChar (ZMod p) K) (v w : Div p) :
    (∑ z, term ψ v w z) = ordinaryPart ψ v w := by
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : Q z = 0
  · rw [if_pos hz,anisotropic_of_mod hp h z hz,term_zero]
  · exact (if_neg hz).symm

omit [CharZero K] in
private theorem direction_univ (ψ : AddChar (ZMod p) K) (v w : Div p) (a : ZMod p) :
    (∑ x, term ψ v w (x,a*x)) = direction ψ v w (1,a) := by
  have h := Finset.sum_erase_add (s:=(Finset.univ : Finset (ZMod p)))
    (fun x => term ψ v w (x,a*x)) (Finset.mem_univ 0)
  simpa only [direction,orbitSum,mul_zero,mul_one,mul_comm,
    show term ψ v w (0,0)=0 from term_zero ψ v w,add_zero] using h.symm

theorem split_factor (a b : ZMod p) (ha : Isotropic a) (hb : Isotropic b) (hn : a≠b) (x y : ZMod p) :
    Q (x,y)=(y-a*x)*(y-b*x) := by
  unfold Isotropic at ha hb
  have h₀ : (a-b)*(a+b+1)=0 := by linear_combination ha-hb
  have h₁ := (mul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr hn)
  have h₂ : a*b=1 := by linear_combination a*h₁-ha
  simp only [Q]
  linear_combination x*y*h₁ - x^2*h₂

omit [CharZero K] in
/-- Full projective decomposition in the split case. The two isotropic axes
are counted once, including when p=7. -/
theorem split_sum (ψ : AddChar (ZMod p) K) (v w : Div p)
    (a b : ZMod p) (ha : Isotropic a) (hb : Isotropic b) (hn : a≠b) :
    (∑ z, term ψ v w z) = ordinaryPart ψ v w + direction ψ v w (1,a) + direction ψ v w (1,b) := by
  let F := term ψ v w
  have point (x y : ZMod p) : F (x,y) =
      (if Q (x,y)=0 then 0 else F (x,y)) +
      (if y=a*x then F (x,y) else 0) + (if y=b*x then F (x,y) else 0) := by
    simp only [split_factor a b ha hb hn,mul_eq_zero,sub_eq_zero]
    by_cases h₁ : y=a*x <;> by_cases h₂ : y=b*x
    · have hx := (mul_eq_zero.mp (show (a-b)*x=0 by linear_combination h₂-h₁)).resolve_left
        (sub_ne_zero.mpr hn)
      have hy : y=0 := by rw [h₁,hx,mul_zero]
      simp [hx,hy,F,term_zero,show term ψ v w (0,0)=0 from term_zero ψ v w]
    · rw [if_pos (Or.inl h₁),if_pos h₁,if_neg h₂,zero_add,add_zero]
    · rw [if_pos (Or.inr h₂),if_neg h₁,if_pos h₂,zero_add,zero_add]
    · simp [h₁,h₂]
  rw [Fintype.sum_prod_type,←direction_univ,←direction_univ]
  calc
    _ = ∑ x, ∑ y, ((if Q (x,y)=0 then 0 else F (x,y)) +
        (if y=a*x then F (x,y) else 0) + (if y=b*x then F (x,y) else 0)) := by
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => point x y
    _ = _ := by simp [Finset.sum_add_distrib,F,ordinaryPart,Fintype.sum_prod_type]

end Heisenberg.AbelianPairing
