import Heisenberg.NonlinearPerturbation
import Heisenberg.LadderPairing

namespace Heisenberg.OperatorJet

open Heisenberg.NonlinearPerturbation Heisenberg.LadderPairing

variable {k : Type*} [Field k] {p : ℕ} [hp' : Fact p.Prime] [Algebra (ZMod p) k]

/-- Absolute finite ladder index corresponding to the centered position d. -/
def slot (p : ℕ) (d : ℤ) : ZMod p := middle p + d

def displacement (i : ZMod p) : ℤ := (i.val : ℤ) - (p / 2 : ℕ)

private theorem odd_size (hp : 11 ≤ p) : 2*(p/2)+1=p := by
  have ho := Nat.Prime.mod_two_eq_one_iff_ne_two.mpr (show p ≠ 2 by omega)
  omega

theorem slot_displacement (i : ZMod p) : slot p (displacement i) = i := by
  rw [slot,displacement,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
  unfold middle
  abel

theorem displacement_bound (hp : 11 ≤ p) (i : ZMod p) : (displacement i).natAbs ≤ p/2 := by
  have ho := odd_size hp
  have hi := i.val_lt
  unfold displacement
  omega

private theorem slot_val (hp : 11 ≤ p) {d : ℤ} (hd : d.natAbs ≤ p/2) :
    ((slot p d).val : ℤ) = ((p/2:ℕ) : ℤ) + d := by
  have ho := odd_size hp
  let a := ((p/2:ℕ) : ℤ)+d
  have h₀ : 0 ≤ a := by unfold a; omega
  have ha : a.toNat < p := by unfold a; omega
  have he : slot p d = (a.toNat : ZMod p) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h₀]
    unfold a
    rw [Int.cast_add,Int.cast_natCast]
    rfl
  rw [he,ZMod.val_natCast_of_lt ha,Int.toNat_of_nonneg h₀]

theorem displacement_slot (hp : 11≤p) {d : ℤ} (hd : d.natAbs ≤ p/2) :
    displacement (slot p d) = d := by
  rw [displacement,slot_val hp hd]
  omega

theorem slot_zero (p : ℕ) : slot p 0 = middle p := by simp [slot]

private theorem slot_succ (p : ℕ) (d : ℤ) : slot p (d+1) = slot p d + 1 := by
  simp [slot,add_assoc]

private theorem slot_pred (p : ℕ) (d : ℤ) : slot p (d-1) = slot p d - 1 := by
  simp [slot,sub_eq_add_neg,add_assoc]

/-- Zero outside the finite range. Both endpoint rules are inherited from the
actual nilpotent matrices on functions on ZMod p. -/
def extend (f : ZMod p → k) (d : ℤ) : k :=
  if d.natAbs ≤ p/2 then f (slot p d) else 0

omit [Algebra (ZMod p) k] in
theorem extend_ray (hp : 11 ≤ p) {a : ℤ} (ha : a.natAbs ≤ p/2) (d : ℤ) :
    extend (ray (slot p a) (1:k)) d = if d=a then 1 else 0 := by
  by_cases hd : d.natAbs ≤ p/2
  · have h : slot p d = slot p a ↔ d = a := by
      constructor
      · intro hs
        rw [← displacement_slot hp hd,hs,displacement_slot hp ha]
      · rintro rfl; rfl
    simp only [extend,if_pos hd,ray,h]
  · have h : d ≠ a := by rintro rfl; contradiction
    simp [extend,hd,h]

omit [Algebra (ZMod p) k] in
theorem extend_raise (hp : 11 ≤ p) (f : ZMod p → k) (d : ℤ) :
    extend (raise f) d = if d.natAbs ≤ p/2 then extend f (d-1) else 0 := by
  by_cases hd : d.natAbs ≤ p/2
  · have hv := slot_val hp hd
    have he : slot p d = 0 ↔ ¬(d-1).natAbs ≤ p/2 := by
      rw [← ZMod.val_eq_zero]
      omega
    change (if d.natAbs ≤ p/2 then (if slot p d = 0 then 0 else f (slot p d - 1)) else 0) = _
    rw [if_pos hd,if_pos hd,extend,slot_pred]
    by_cases h : (d-1).natAbs ≤ p/2 <;> simp [he,h]
  · simp only [extend,if_neg hd]

theorem extend_lower (hp : 11 ≤ p) (κ : k) (f : ZMod p → k) (d : ℤ) :
    extend (lower κ f) d = if d.natAbs ≤ p/2 then
      κ*(central p + ((d+1:ℤ):k))*extend f (d+1) else 0 := by
  by_cases hd : d.natAbs ≤ p/2
  · have hcast : algebraMap (ZMod p) k (slot p d+1) =
        central p + ((d+1:ℤ):k) := by simp [slot,central,add_assoc]
    change (if d.natAbs ≤ p/2 then κ*algebraMap (ZMod p) k (slot p d+1)*f (slot p d+1)
      else 0) = _
    rw [if_pos hd,if_pos hd,← hcast,extend,slot_succ]
    by_cases h : (d+1).natAbs ≤ p/2
    · rw [if_pos h]
    · have ho := odd_size hp
      have hv := slot_val hp hd
      have hj : slot p d+1=0 := by
        have he : (slot p d).val+1=p := by omega
        simpa using congrArg (fun n : ℕ => (n:ZMod p)) he
      simp [hj,h]
  · simp only [extend,if_neg hd]

/-- The oscillator rotated by one of the three cube-root phases. -/
def rotated (κ u : k) : Module.End k (ZMod p → k) := u • raise + u⁻¹ • lower κ

def powerSum (κ u : k) (m : ℕ) : Module.End k (ZMod p → k) :=
  rotated κ 1 ^ m + rotated κ u ^ m + rotated κ u⁻¹ ^ m

theorem rotated_entry (hp : 11 ≤ p) (κ u : k) (a : ℤ) (ha : a.natAbs ≤ p/2)
    (m : ℕ) (d : ℤ) :
    extend ((rotated κ u ^ m) (ray (slot p a) 1)) d =
      rotatedPower (p/2) κ (central p) u u⁻¹ a m d := by
  induction m generalizing d with
  | zero => rw [pow_zero,Module.End.one_apply,extend_ray hp ha,rotatedPower]
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,rotatedPower]
    let f := (rotated κ u ^ m) (ray (slot p a) 1)
    have hlin : extend (rotated κ u f) d =
        u*extend (raise f) d + u⁻¹*extend (lower κ f) d := by
      by_cases hd : d.natAbs ≤ p/2 <;> simp [extend,rotated,hd]
    rw [hlin,extend_raise hp,extend_lower hp]
    by_cases hd : d.natAbs ≤ p/2
    · simp only [if_pos hd, f, ih, mul_assoc]
    · simp only [if_neg hd,mul_zero,add_zero]

theorem sum_entry (hp : 11 ≤ p) (κ u : k) (m : ℕ) {a d : ℤ}
    (ha : a.natAbs ≤ p/2) (hd : d.natAbs ≤ p/2) :
    (powerSum κ u m) (ray (slot p a) 1) (slot p d) =
      directionSum (p/2) κ (central p) u m a d := by
  have rot (v : k) : (rotated κ v ^ m) (ray (slot p a) 1) (slot p d) =
      rotatedPower (p/2) κ (central p) v v⁻¹ a m d := by
    simpa only [extend,if_pos hd] using rotated_entry hp κ v a ha m d
  simp only [powerSum,LinearMap.add_apply,Pi.add_apply,directionSum,rot,inv_one]

theorem middle_entry (hp : 11 ≤ p) (κ u : k) (hu : u≠0) (m : ℕ) :
    powerSum κ u m (ray (middle p) 1) (middle p) =
      3*finitePower (p/2) κ (central p) m 0 := by
  have hzero : (0:ℤ).natAbs ≤ p/2 := Nat.zero_le _
  simpa only [slot_zero,diagonal_sum _ _ _ u hu] using sum_entry hp κ u m hzero hzero

theorem fourth_action (hp : 11 ≤ p) (κ u : k) (hω : u^2+u+1=0)
    (f : ZMod p → k) (i : ZMod p) :
    powerSum κ u 4 f i = powerSum κ u 4 (ray i 1) i * f i := by
  have vanishes (j : ZMod p) (h : j ≠ i) : powerSum κ u 4 (ray j 1) i = 0 := by
    have hne : displacement j ≠ displacement i := fun he => h (by
      rw [←slot_displacement j,he,slot_displacement])
    have ht := (sum_entry hp κ u 4 (displacement_bound hp j) (displacement_bound hp i)).trans
      (fourth_diagonal _ _ _ _ hω _ _ hne)
    simpa only [slot_displacement] using ht
  have decomp : f = ∑ j, f j • ray j (1:k) := by
    funext j
    simp [Finset.sum_apply,ray]
  conv_lhs => rw [decomp]
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  · intro j _ hj
    rw [map_smul,Pi.smul_apply,vanishes j hj,smul_zero]
  · simp

section Algebra

variable {M : Type*} [AddCommGroup M] [Module k M]

private theorem cube_expansion (P B : Module.End k M) (x y : k) :
    (x • P + y • B)^3 = x^3 • (P^3) + y^3 • (B^3) +
      (x^2*y) • (P*P*B + P*B*P + B*P*P) +
      (x*y^2) • (P*B*B + B*P*B + B*B*P) := by
  simp only [pow_succ,pow_zero,mul_one,one_mul,mul_add,add_mul,smul_mul_assoc,
    mul_smul_comm,smul_smul,smul_add]
  module

private theorem sum_cubes (P B : Module.End k M) (u : k) (hω : u^2+u+1=0) :
    ((1:k) • P + (1:k) • B)^3 + (u • P + u^2 • B)^3 + (u^2 • P + u • B)^3 =
      (3:k) • (P^3+B^3) := by
  have h3 : u^3 = 1 := by linear_combination (u-1)*hω
  have h6 : (u^2)^3 = 1 := by rw [←pow_mul,show 2*3=3*2 by decide,pow_mul,h3,one_pow]
  have hcross : 1+u^2*u^2+(u^2)^2*u=0 := by linear_combination (u^3-u+1)*hω
  rw [cube_expansion,cube_expansion,cube_expansion]
  simp only [h3,h6,one_pow,one_mul,one_smul]
  calc
    _ = (3:k) • (P^3+B^3) + (1+u^2*u^2+(u^2)^2*u) •
          (P*P*B+P*B*P+B*P*P+P*B*B+B*P*B+B*B*P) := by module
    _ = _ := by rw [hcross,zero_smul,add_zero]

private theorem root_inv {u : k} (hω : u^2+u+1=0) : u⁻¹=u^2 := by
  apply inv_eq_of_mul_eq_one_left
  linear_combination (u-1)*hω

private theorem last_direction (P B : Module.End k M) (u : k) (hω : u^2+u+1=0) :
    u^2 • P + u • B = -(P+B+(u • P + u^2 • B)) := by
  have he : u^2 = -1-u := by linear_combination hω
  rw [he]
  module

end Algebra

theorem linear_sum (κ u : k) (hω : u^2+u+1=0) : powerSum (p:=p) κ u 1 = 0 := by
  simp only [powerSum,rotated,pow_one,inv_one,one_smul,inv_inv]
  rw [root_inv hω,last_direction _ _ _ hω,add_neg_cancel]

theorem quadratic_sum (κ u : k) (hω : u^2+u+1=0) :
    powerSum (p:=p) κ u 2 = oscillator κ := by
  simp only [powerSum,rotated,inv_one,one_smul,inv_inv]
  have neg_square (A : Module.End k (ZMod p → k)) : (-A)^2 = A^2 := by
    rw [pow_two,pow_two]
    exact neg_mul_neg A A
  rw [root_inv hω,last_direction _ _ _ hω,neg_square,hamiltonian_identity _ _ _ hω]
  apply LinearMap.ext
  intro f
  funext i
  change 3 * ((if i=0 then 0 else κ * algebraMap (ZMod p) k (i-1+1) * f (i-1+1)) +
    κ * algebraMap (ZMod p) k (i+1) * (if i+1=0 then 0 else f (i+1-1))) =
      oscillatorValue κ i * f i
  have hlow : (if i=0 then 0 else κ * algebraMap (ZMod p) k (i-1+1) * f (i-1+1)) =
      κ * algebraMap (ZMod p) k i * f i := by by_cases hi : i=0 <;> simp [hi]
  have hup : κ * algebraMap (ZMod p) k (i+1) * (if i+1=0 then 0 else f (i+1-1)) =
      κ * algebraMap (ZMod p) k (i+1) * f i := by
    by_cases hi : i+1=0
    · rw [hi,map_zero,mul_zero,zero_mul,zero_mul]
    · rw [if_neg hi,add_sub_cancel_right]
  rw [hlow,hup]
  simp only [oscillatorValue,map_mul,map_add,map_one,map_ofNat]
  ring

theorem cubic_sum (κ u : k) (hω : u^2+u+1=0) :
    powerSum (p:=p) κ u 3 = (3:k) • (raise^3 + lower κ^3) := by
  simp only [powerSum,rotated,inv_one,inv_inv]
  rw [root_inv hω]
  exact sum_cubes _ _ u hω

/-- The genuinely truncated third-order perturbation. -/
def cubic (κ v : k) : Module.End k (ZMod p → k) :=
  v • (raise^3 + lower κ^3)

omit [Algebra (ZMod p) k] in
private theorem up_cube (hp : 11 ≤ p) (f : ZMod p → k) {d : ℤ} (hd : d.natAbs ≤ p/2) :
    extend ((raise^3) f) d = extend f (d-3) := by
  simp only [pow_succ,pow_zero,one_mul,Module.End.mul_apply,extend_raise hp,if_pos hd]
  rw [show d-1-1-1=d-3 by omega]
  by_cases h : (d-3).natAbs ≤ p/2
  · rw [if_pos (by omega : (d-1).natAbs ≤ p/2),if_pos (by omega : (d-1-1).natAbs ≤ p/2)]
  · simp [extend,h]

private theorem down_cube (hp : 11 ≤ p) (κ : k) (f : ZMod p → k)
    {d : ℤ} (hd : d.natAbs ≤ p/2) :
    extend ((lower κ^3) f) d =
      κ^3*(central p+d+1)*(central p+d+2)*(central p+d+3)*extend f (d+3) := by
  simp only [pow_succ,pow_zero,one_mul,Module.End.mul_apply,extend_lower hp,if_pos hd]
  rw [show d+1+1+1=d+3 by omega]
  by_cases h : (d+3).natAbs ≤ p/2
  · rw [if_pos (by omega : (d+1).natAbs ≤ p/2),if_pos (by omega : (d+1+1).natAbs ≤ p/2)]
    push_cast
    ring
  · simp [extend,h]

theorem cubic_extension (hp : 11 ≤ p) (κ v : k) (f : ZMod p → k) (d : ℤ) :
    extend (cubic κ v f) d = third (p/2) κ (central p) v (extend f) d := by
  have clip (i : ℤ) : atPosition (p/2) (extend f) i = extend f i := by
    by_cases hi : i.natAbs ≤ p/2 <;> simp [atPosition,extend,hi]
  by_cases hd : d.natAbs ≤ p/2
  · have he : extend (cubic κ v f) d =
        v*(extend ((raise^3) f) d + extend ((lower κ^3) f) d) := by
      simp [extend,cubic,hd,mul_add]
    rw [he,up_cube hp f hd,down_cube hp κ f hd]
    unfold third
    rw [atPosition,if_pos hd,clip,clip]
  · simp only [extend,third,atPosition,if_neg hd]

/-- Central eigenvalue gaps at finite displacements, in the same basis as
the matrix entries. -/
theorem gap_formula (hp : 11 ≤ p) (κ : k) (d : ℤ) :
    oscillatorValue κ (slot p d) = 6*κ*(d:k) := by
  have hc := central_double (k:=k) hp
  simp only [central] at hc
  simp only [oscillatorValue,slot,map_mul,map_add,map_one,map_ofNat,map_intCast]
  linear_combination 3*κ*hc

def correction (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] (κ v : k) (i : ZMod p) : k :=
  if i = middle p then 0 else -(cubic κ v (ray (middle p) 1) i) / oscillatorValue κ i

theorem correction_extension (hp : 11 ≤ p) (κ v : k) :
    extend (correction p κ v) = thirdVector (p/2) κ (central p) v := by
  have hpoint : extend (ray (middle p) (1:k)) = point := by
    funext d
    simpa only [slot_zero,point] using extend_ray (k:=k) hp (a:=0) (Nat.zero_le _) d
  funext d
  by_cases hd : d.natAbs ≤ p/2
  · have hj : slot p d = middle p ↔ d = 0 := by
      have he := displacement_slot hp (d:=0) (Nat.zero_le _)
      rw [slot_zero] at he
      exact ⟨fun e => by rw [←displacement_slot hp hd,e,he],fun e => e ▸ slot_zero p⟩
    have row := cubic_extension hp κ v (ray (middle p) 1) d
    rw [hpoint,extend,if_pos hd] at row
    rw [extend,if_pos hd,correction,row,gap_formula hp,thirdVector]
    simp only [hj]
  · simp [extend,hd,thirdVector,third,atPosition]

theorem cubic_feedback (hp : 11 ≤ p) (κ v : k) (hκ : 3*κ^2+1=0) :
    cubic κ v (correction p κ v) (middle p) = 5*v^2/72 := by
  have h := cubic_extension hp κ v (correction p κ v) 0
  rw [correction_extension hp,cubic_return_central hp κ v hκ] at h
  simpa only [extend,if_pos (show (0:ℤ).natAbs ≤ p/2 from Nat.zero_le _),slot_zero] using h

end Heisenberg.OperatorJet
