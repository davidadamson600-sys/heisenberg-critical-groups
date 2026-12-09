import Heisenberg.Perturbation
import Mathlib.Data.Nat.Prime.Factorial

namespace Heisenberg.NonlinearPerturbation

variable {k : Type*} [Field k]

/-- Coordinates are displacements from the middle. The finite ladder of radius r
has the 2r+1 basis positions −r,…,r. Both bounding edges are cut. -/
def finitePower (r : ℕ) (κ n : k) : ℕ → ℤ → k
  | 0, d => if d=0 then 1 else 0
  | m+1, d => if d.natAbs ≤ r then finitePower r κ n m (d-1) +
      κ*(n+((d+1:ℤ):k))*finitePower r κ n m (d+1) else 0

theorem walk_support (κ n : k) (m : ℕ) (d : ℤ) (h : m<d.natAbs) :
    Perturbation.walk κ n m d = 0 := by
  induction m generalizing d with
  | zero =>
    have hd : d≠0 := by omega
    simp [Perturbation.walk,hd]
  | succ m ih =>
    rw [Perturbation.walk, ih (d-1) (by omega), ih (d+1) (by omega)]
    simp

/-- A returning path of length at most 2r never leaves the finite ladder.
The stronger displacement bound closes the induction at boundary positions. -/
theorem finitePower_eq (r : ℕ) (κ n : k) (m : ℕ) (d : ℤ) (h : m+d.natAbs ≤ 2*r) :
    finitePower r κ n m d = Perturbation.walk κ n m d := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih =>
    by_cases hd : d.natAbs ≤ r
    · rw [finitePower,if_pos hd,Perturbation.walk, ih (d-1) (by omega), ih (d+1) (by omega)]
    · rw [finitePower,if_neg hd,walk_support κ n (m+1) d (by omega)]

variable {p : ℕ} [hp' : Fact p.Prime] [Algebra (ZMod p) k]

def central (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] : k := algebraMap (ZMod p) k (middle p)

theorem central_double (hp : 11≤p) : 2*(central p : k)+1=0 := by
  have h₂ : algebraMap (ZMod p) k 2 = 2 := by
    rw [show (2 : ZMod p) = 1+1 by ring,map_add,map_one]
    ring
  simpa only [central,map_add,map_mul,map_one,map_zero,h₂] using
    congrArg (algebraMap (ZMod p) k) (middle_eq (p:=p) (by omega))

theorem finite_central_moments (hp : 11 ≤ p) (κ : k) (hκ : 3*κ^2+1=0) :
    let D := fun m => finitePower (p/2) κ (central p) m 0
    2*D 4 = -1 ∧ D 6=0 ∧ 8*D 8=35 := by
  have eq (m : ℕ) (hm : m≤8) :
      finitePower (p/2) κ (central p) m 0 = Perturbation.ladderPower κ (middle p) m 0 := by
    rw [finitePower_eq (h := by simp; omega)]
    simpa [central] using (Perturbation.lift_walk κ (middle p) m 0 (by simp; omega)).symm
  dsimp only
  rw [eq 4 (by decide),eq 6 (by decide),eq 8 (by decide)]
  exact Perturbation.central_moments hp κ hκ

/-- A matrix entry of a power of the rotated finite raising/lowering operator.
The source a and target d use integer displacements from the central eigenstate. -/
def rotatedPower (r : ℕ) (κ n u v : k) (a : ℤ) : ℕ → ℤ → k
  | 0,d => if d=a then 1 else 0
  | m+1,d => if d.natAbs ≤ r then
      u*rotatedPower r κ n u v a m (d-1) +
      v*κ*(n+((d+1:ℤ):k))*rotatedPower r κ n u v a m (d+1) else 0

theorem unrotated_middle (r : ℕ) (κ n : k) (m : ℕ) (d : ℤ) :
    rotatedPower r κ n 1 1 0 m d = finitePower r κ n m d := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih => simp only [rotatedPower,finitePower,ih,one_mul]

theorem phase_power (r : ℕ) (κ n u : k) (hu : u≠0) (a d : ℤ) (m : ℕ) :
    rotatedPower r κ n u u⁻¹ a m d =
      u^(d-a)*rotatedPower r κ n 1 1 a m d := by
  induction m generalizing d with
  | zero =>
    by_cases h : d=a
    · simp [rotatedPower,h]
    · simp [rotatedPower,h]
  | succ m ih =>
    simp only [rotatedPower]
    split_ifs with h
    · have up : u*u^(d-1-a) = u^(d-a) := by
        rw [← zpow_one_add₀ hu,show 1 + (d-1-a) = d-a by omega]
      have dn : u⁻¹*u^(d+1-a) = u^(d-a) := by
        rw [← zpow_neg_one, ← zpow_add₀ hu,show -1 + (d+1-a) = d-a by omega]
      rw [ih (d-1),ih (d+1)]
      linear_combination (rotatedPower r κ n 1 1 a m (d-1))*up +
        (κ*(n+((d+1:ℤ):k))*rotatedPower r κ n 1 1 a m (d+1))*dn
    · simp

theorem phase_support (r : ℕ) (κ n : k) (a d : ℤ) (m : ℕ)
    (h : m<(d-a).natAbs ∨ (d-a)%2 ≠ (m:ℤ)%2) :
    rotatedPower r κ n 1 1 a m d=0 := by
  induction m generalizing d with
  | zero =>
    have ha : d≠a := by rintro rfl; simp at h
    simp [rotatedPower,ha]
  | succ m ih =>
    simp only [rotatedPower,ih (d-1) (by omega),ih (d+1) (by omega),mul_zero,add_zero,ite_self]

/-- Cube-root summation over the three directions W,D,−W−D. -/
def directionSum (r : ℕ) (κ n u : k) (m : ℕ) (a d : ℤ) : k :=
  rotatedPower r κ n 1 1 a m d + rotatedPower r κ n u u⁻¹ a m d +
    rotatedPower r κ n u⁻¹ (u⁻¹)⁻¹ a m d

theorem diagonal_sum (r : ℕ) (κ n u : k) (hu : u≠0) (m : ℕ) :
    directionSum r κ n u m 0 0=3*finitePower r κ n m 0 := by
  unfold directionSum
  rw [phase_power r κ n u hu,phase_power r κ n u⁻¹ (inv_ne_zero hu)]
  simp only [sub_self,zpow_zero,one_mul,unrotated_middle]
  ring

private theorem omega_weight (u : k) (hω : u^2+u+1=0) (q : ℤ) (hq : ¬ 3∣q) :
    1+u^q+(u⁻¹)^q=0 := by
  have hu : u≠0 := by rintro rfl; simp at hω
  have h3 : u^3=1 := by linear_combination (u-1)*hω
  have hi : u⁻¹ = u^2 := by
    apply inv_eq_of_mul_eq_one_left
    linear_combination h3
  have reduce (x : k) (hx : x ≠ 0) (hx3 : x^3=1) : x^q=x^(q%3) := by
    conv_lhs => rw [show q = q%3+3*(q/3) by omega]
    rw [zpow_add₀ hx, zpow_mul,show x^(3:ℤ)=1 by rw [zpow_ofNat,hx3], one_zpow,mul_one]
  have hn3 : (u⁻¹)^3=1 := by rw [inv_pow, h3,inv_one]
  rw [reduce u hu h3,reduce u⁻¹ (inv_ne_zero hu) hn3,hi]
  rcases (show q%3=1 ∨ q%3=2 by omega) with hh | hh
  · rw [hh,zpow_one,zpow_one]
    linear_combination hω
  · rw [hh,zpow_ofNat,zpow_ofNat]
    linear_combination hω + u*(u-1)*hω

private theorem off_phase (r : ℕ) (κ n u : k) (hω : u^2+u+1=0)
    (m : ℕ) (a d : ℤ) (hd : ¬3∣d-a) : directionSum r κ n u m a d=0 := by
  have hu : u≠0 := by rintro rfl; simp at hω
  unfold directionSum
  rw [phase_power r κ n u hu,phase_power r κ n u⁻¹ (inv_ne_zero hu)]
  linear_combination rotatedPower r κ n 1 1 a m d * omega_weight u hω (d-a) hd

/-- In the fourth-power sum every coefficient off the original index vanishes.
This proves diagonality of the order-two perturbation, including on the edges. -/
theorem fourth_diagonal (r : ℕ) (κ n u : k) (hω : u^2+u+1=0)
    (a d : ℤ) (hd : a≠d) : directionSum r κ n u 4 a d = 0 := by
  by_cases h : 3 ∣ d-a
  · have hsup : 4<(d-a).natAbs ∨ (d-a)%2 ≠ 4%2 := by omega
    have hu : u≠0 := by rintro rfl; simp at hω
    unfold directionSum
    rw [phase_power r κ n u hu,phase_power r κ n u⁻¹ (inv_ne_zero hu),
      phase_support r κ n a d 4 hsup]
    simp
  · exact off_phase r κ n u hω 4 a d h

def point (d : ℤ) : k := if d=0 then 1 else 0

def atPosition (r : ℕ) (w : ℤ → k) (d : ℤ) : k :=
  if d.natAbs ≤ r then w d else 0

/-- H₃ = v(P³+B³), with the finite boundary on its source and target. -/
def third (r : ℕ) (κ n v : k) (w : ℤ → k) (d : ℤ) : k :=
  atPosition r (fun i => v * (atPosition r w (i-3) + κ^3 *
    (n+i+1)*(n+i+2)*(n+i+3) * atPosition r w (i+3))) d

/-- Order-three eigenvector correction obtained by solving the diagonal gap equation. -/
def thirdVector (r : ℕ) (κ n v : k) (d : ℤ) : k :=
  if d=0 then 0 else -(third r κ n v point d)/(6*κ*(d:k))

theorem cubic_returns (r : ℕ) (hr : 3≤r) (κ n v : k) :
    third r κ n v (thirdVector r κ n v) 0 =
      v*((-(v*κ^3*n*(n-1)*(n-2)))/(6*κ*(-3)) +
        κ^3*(n+1)*(n+2)*(n+3)*(-v/(6*κ*3))) := by
  norm_num [third, thirdVector, atPosition, point, hr]
  ring_nf
  simp

theorem denominator_ne (hp : 11 ≤ p) (n : ℕ) (hn : n ∣ (10:ℕ).factorial ^ 3) :
    (n:k) ≠ 0 := by
  have hdiv : ¬ p ∣ n := by
    intro h
    have hpow := hp'.out.dvd_of_dvd_pow (h.trans hn)
    exact (show ¬p ≤ 10 by omega) (hp'.out.dvd_factorial.mp hpow)
  have hc := (algebraMap (ZMod p) k).injective.ne
    (show (n:ZMod p) ≠ 0 from fun he => hdiv ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp he))
  simpa only [map_natCast,map_zero] using hc

/-- The off-diagonal order-six term from the two possible displacements at order three. -/
theorem cubic_return_central (hp : 11≤p) (κ v : k) (hκ : 3*κ^2+1=0) :
    third (p/2) κ (central p) v (thirdVector (p/2) κ (central p) v) 0 = 5*v^2/72 := by
  rw [cubic_returns _ (by omega)]
  have hk : κ≠0 := by rintro rfl; simp at hκ
  have hm := central_double (k:=k) hp
  have k18 : (18:k) ≠ 0 := denominator_ne (k:=k) hp 18 (by decide)
  have k72 : (72:k) ≠ 0 := denominator_ne (k:=k) hp 72 (by decide)
  have hden : (18:k)*κ ≠ 0 := mul_ne_zero k18 hk
  let n := central (k:=k) p
  change v*((-(v*κ^3*n*(n-1)*(n-2)))/(6*κ*(-3)) +
        κ^3*(n+1)*(n+2)*(n+3)*(-v/(6*κ*3))) = _
  rw [show 6*κ*(-3) = -(18*κ) by ring, show 6*κ*3 = 18*κ by ring, neg_div_neg_eq]
  calc
    _ = (v^2*κ^3*(n*(n-1)*(n-2)-(n+1)*(n+2)*(n+3)))/(18*κ) := by
      simp only [div_eq_mul_inv]
      ring
    _ = 5*v^2/72 := by
      apply (div_eq_div_iff hden k72).mpr
      change 2*n+1=0 at hm
      linear_combination -162*v^2*κ^3*(2*n+1)*hm-90*v^2*κ*hκ


/-- The central entry of H₂ for the centered ladder. -/
def firstCoefficient (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] (κ v : k) : k :=
  3*v^2 + (3*finitePower (p/2) κ (central p) 4 0)/12

/-- The central entry of H₆ plus the off-diagonal feedback from H₃. -/
def nextCoefficient (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] (κ v : k) : k :=
  v^4/4 + (v^2*(3*finitePower (p/2) κ (central p) 4 0))/24 +
      (3*finitePower (p/2) κ (central p) 8 0)/20160 +
      third (p/2) κ (central p) v (thirdVector (p/2) κ (central p) v) 0

theorem cleared_coefficients (hp : 11≤p) (κ v : k) (hκ : 3*κ^2+1=0) :
    24*firstCoefficient p κ v = 72*v^2-3 ∧
    41472*nextCoefficient p κ v = 10368*v^4+288*v^2+27 := by
  let d4 := finitePower (p/2) κ (central p) 4 0
  let d8 := finitePower (p/2) κ (central p) 8 0
  obtain ⟨h4,_,h8⟩ := finite_central_moments hp κ hκ
  change 2*d4 = -1 at h4
  change 8*d8 = 35 at h8
  have k4 : (4:k) ≠ 0 := denominator_ne (k:=k) hp 4 (by decide)
  have k12 : (12:k) ≠ 0 := denominator_ne (k:=k) hp 12 (by decide)
  have k24 : (24:k) ≠ 0 := denominator_ne (k:=k) hp 24 (by decide)
  have k72 : (72:k) ≠ 0 := denominator_ne (k:=k) hp 72 (by decide)
  have k1536 : (1536:k) ≠ 0 := denominator_ne (k:=k) hp 1536 (by decide)
  have k20160 : (20160:k) ≠ 0 := denominator_ne (k:=k) hp 20160 (by decide)
  have c8 : 3*d8/20160 = 1/1536 := by
    apply (div_eq_div_iff k20160 k1536).mpr
    linear_combination 576*h8
  constructor
  · change 24*(3*v^2 + 3*d4/12) = _
    linear_combination 2*(div_mul_cancel₀ (3*d4) k12) + 3*h4
  · unfold nextCoefficient
    rw [cubic_return_central hp κ v hκ]
    change 41472*(v^4/4 + v^2*(3*d4)/24 + 3*d8/20160 + 5*v^2/72) = _
    rw [c8]
    linear_combination 10368*(div_mul_cancel₀ (v^4) k4) +
      1728*(div_mul_cancel₀ (v^2*(3*d4)) k24) +
      27*(div_mul_cancel₀ (1:k) k1536) + 576*(div_mul_cancel₀ (5*v^2) k72) +
      2592*v^2*h4

/-- The oscillator parameters lie in a splitting field k. The twist descends to
the prime field. Both scalar vanishings can be tested there. -/
theorem coefficient_exceptions (hp : 11≤p) (κ : k) (hκ : 3*κ^2+1=0) (t : ZMod p) :
    let v := (1-2*algebraMap (ZMod p) k t)/6
    (firstCoefficient p κ v = 0 ↔ Exceptional t) ∧
      (Exceptional t → (nextCoefficient p κ v = 0 ↔ p=19)) := by
  let A := algebraMap (ZMod p) k
  let v := (1-2*A t)/6
  change (firstCoefficient p κ v = 0 ↔ Exceptional t) ∧
      (Exceptional t → (nextCoefficient p κ v = 0 ↔ p=19))
  have k6 : (6:k) ≠ 0 := denominator_ne (k:=k) hp 6 (by decide)
  have k24 : (24:k) ≠ 0 := denominator_ne (k:=k) hp 24 (by decide)
  have k41472 : (41472:k) ≠ 0 := denominator_ne (k:=k) hp 41472 (by decide)
  have hv : 2*A t-1 = -(6*v) := by
    linear_combination (div_mul_cancel₀ (1-2*A t) k6)
  obtain ⟨e2,e6⟩ := cleared_coefficients hp κ v hκ
  have h₂ : 24*firstCoefficient p κ v = A (2*(2*t-1)^2-3) := by
    simp only [map_sub,map_pow,map_mul,map_one,show A 2=2 from map_ofNat _ _,show A 3=3 from map_ofNat _ _]
    rw [hv]
    linear_combination e2
  have h₆ : 41472*nextCoefficient p κ v = A (nextNumerator t) := by
    simp only [nextNumerator,map_add,map_pow,map_sub,map_mul,map_one,
      show A 2=2 from map_ofNat _ _,show A 8=8 from map_ofNat _ _,show A 27=27 from map_ofNat _ _]
    rw [hv]
    linear_combination e6
  have mapz (a : ZMod p) : A a = 0 ↔ a=0 := by
    constructor
    · intro h
      exact A.injective (h.trans (map_zero A).symm)
    · rintro rfl
      exact map_zero A
  constructor
  · calc
      _ ↔ 24*firstCoefficient p κ v = 0 := by rw [mul_eq_zero,or_iff_right k24]
      _ ↔ 2*(2*t-1)^2-3 = 0 := h₂ ▸ mapz _
      _ ↔ Exceptional t := sub_eq_zero
  · intro ht
    calc
      _ ↔ 41472*nextCoefficient p κ v = 0 := by rw [mul_eq_zero,or_iff_right k41472]
      _ ↔ nextNumerator t=0 := h₆ ▸ mapz _
      _ ↔ p=19 := next_vanishes_iff_19 (by omega) ht

section FormalJet

variable {ι : Type*} [DecidableEq ι]

/-- Equality of the coefficient of hⁿ in H(h)w(h)=λ(h)w(h). -/
def coefficientEquation (H : ℕ → (ι → k) →ₗ[k] (ι → k)) (w : ℕ → ι → k)
    (ev : ℕ → k) (n : ℕ) (i : ι) : Prop :=
  (∑ j ∈ Finset.range (n+1), H j (w (n-j)) i) =
    ∑ j ∈ Finset.range (n+1), ev j * w (n-j) i

/-- Perturbation at a simple zero of a diagonal leading operator. A diagonal
second-order perturbation leaves the first eigenvector changes at order three.
At order six exactly one off-diagonal correction enters the eigenvalue. -/
theorem sixth_coefficient (o : ι) (D B : ι → k) (hD : D o=0)
    (hg : ∀ i, i ≠ o → D i ≠ 0) (H : ℕ → (ι → k) →ₗ[k] (ι → k))
    (h0 : ∀ f i, H 0 f i=D i*f i) (h1 : H 1=0)
    (h2 : ∀ f i, H 2 f i=B i*f i)
    (w : ℕ → ι → k) (ev : ℕ → k) (hw : w 0 = fun i => if i=o then 1 else 0)
    (hn : ∀ j, 0<j → w j o=0) (hl : ev 0=0)
    (he : ∀ n, n≤6 → ∀ i, coefficientEquation H w ev n i) :
    let b := fun i => if i=o then 0 else -(H 3 (w 0) i)/D i
    ev 2=B o ∧ ev 3=H 3 (w 0) o ∧ ev 4=H 4 (w 0) o ∧
    ev 5=H 5 (w 0) o ∧ ev 6=H 6 (w 0) o + H 3 b o := by
  have wo : w 0 o=1 := by simp [hw]
  have wn (i : ι) (hi : i≠o) : w 0 i=0 := by simp [hw,hi]
  have eq1 (i : ι) : D i*w 1 i = ev 1*w 0 i := by
    simpa [coefficientEquation,Finset.sum_range_succ,h0,h1,hl] using he 1 (by decide) i
  have l1 : ev 1=0 := by simpa [hD,wo] using (eq1 o).symm
  have w1 : w 1=0 := by
    funext i
    by_cases hi : i=o
    · subst i; exact hn _ (by decide)
    · exact (mul_eq_zero.mp (by simpa [l1] using eq1 i)).resolve_left (hg i hi)
  have eq2 (i : ι) : D i*w 2 i+B i*w 0 i = ev 2*w 0 i := by
    simpa [coefficientEquation,Finset.sum_range_succ,h0,h1,h2,hl,l1,w1] using he 2 (by decide) i
  have l2 : ev 2=B o := by simpa [hD,wo] using (eq2 o).symm
  have w2 : w 2=0 := by
    funext i
    by_cases hi : i=o
    · subst i; exact hn _ (by decide)
    · exact (mul_eq_zero.mp (by simpa [wn i hi] using eq2 i)).resolve_left (hg i hi)
  have eq3 (i : ι) : D i*w 3 i+H 3 (w 0) i=ev 3*w 0 i := by
    simpa [coefficientEquation,Finset.sum_range_succ,h0,h1,h2,hl,l1,w1,w2]
      using he 3 (by decide) i
  have l3 : ev 3=H 3 (w 0) o := by simpa [hD,wo] using (eq3 o).symm
  have w3 : w 3=(fun i => if i=o then 0 else -(H 3 (w 0) i)/D i) := by
    funext i
    by_cases hi : i=o
    · subst i; simp [hn]
    · rw [if_neg hi]
      apply (eq_div_iff (hg _ hi)).mpr
      have hz : D i*w 3 i+H 3 (w 0) i=0 := by simpa [wn i hi] using eq3 i
      linear_combination hz
  refine ⟨l2,l3,?_,?_,?_⟩
  · simpa [coefficientEquation,Finset.sum_range_succ,h0,h1,h2,hD,hl,wo,hn,l1,w1,w2]
      using (he 4 (by decide) o).symm
  · simpa [coefficientEquation,Finset.sum_range_succ,h0,h1,h2,hD,hl,wo,hn,l1,w1,w2]
      using (he 5 (by decide) o).symm
  · simpa [coefficientEquation,Finset.sum_range_succ,h0,h1,h2,hD,hl,wo,hn,l1,w1,w2,
      w3,add_comm] using (he 6 (by decide) o).symm

end FormalJet

end Heisenberg.NonlinearPerturbation
