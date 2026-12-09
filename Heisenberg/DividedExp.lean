import Heisenberg.GridParameter
import Mathlib.Data.Matrix.Basic

namespace Heisenberg.ScaledGrid

open TruncatedBCH

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

section Divided

variable {A : Type*} [Ring A] [Algebra R A]

def tailExp (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A] (x : A) : A :=
  ∑ i ∈ Finset.range 9, Ring.inverse ((i+1).factorial:R) • x^i

def divided (h : R) (W : A) : A := speed h • (W * tailExp R (eta h • W))

theorem exp9_tail (x : A) : exp9 R x = 1+x*tailExp R x := by
  unfold exp9 tailExp
  rw [Finset.sum_range_succ',Finset.mul_sum,add_comm]
  simp only [Nat.factorial_zero,Nat.cast_one,Ring.inverse_one,pow_zero,one_smul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm,pow_succ']

theorem exp9_divided (h : R) (W : A) : exp9 R (eta h • W) = 1+h • divided h W := by
  rw [exp9_tail,divided,smul_mul_assoc,smul_smul,eta]

private theorem commute_scale {a b : A} (e : Commute a b) (t : R) : Commute a (t • b) := by
  change a*(t • b) = (t • b)*a
  rw [mul_smul_comm,smul_mul_assoc,e.eq]

theorem divided_nilpotent (h : R) (W : A) (n : ℕ) (hW : W^n=0) :
    (divided h W)^n = 0 := by
  have he : Commute W (tailExp R (eta h • W)) := by
    unfold tailExp
    apply Commute.sum_right
    intro i _
    exact commute_scale ((commute_scale (Commute.refl W) (eta h)).pow_right i) _
  rw [divided,smul_pow,he.mul_pow,hW,zero_mul,smul_zero]

/-- The commutation equation holds one extra order before scalar cancellation. -/
theorem divided_scaled (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (D W : A) (hc : D*W-W*D=1) :
    let B := exp9 R (eta h • D)
    let Q := divided h W
    h • (B*Q) = h • (((1+h^2) • Q + h • (1:A))*B) := by
  let B := exp9 R (eta h • D)
  let Q := divided h W
  have het : (eta h)^10=0 := by rw [eta,mul_pow,hh,zero_mul]
  have e := weyl hu (eta h) het D W hc
  rw [eta_exp hu h hh,exp9_divided h W] at e
  change B * (1+h • Q) = (1+h^2) • ((1+h • Q)*B) at e
  apply add_left_cancel (a:=B)
  calc
    B+h • (B*Q) = B * (1+h • Q) := by rw [mul_add,mul_one,mul_smul_comm]
    _ = _ := by
      rw [e]
      simp only [add_mul,one_mul,smul_mul_assoc,smul_add,smul_smul]
      rw [add_smul (1:R) (h^2) B,one_smul,show h+h^2*h=h*(1+h^2) by ring,pow_two h]
      abel

/-- Powers of a truncated exponential of a single infinitesimal generator. -/
theorem exp9_power (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (A₀ : A) (n : ℕ) :
    exp9 R (h • A₀)^n = exp9 R (h • ((n:R) • A₀)) := by
  induction n with
  | zero => simp [exp9_zero]
  | succ n ih =>
    rw [pow_succ',ih,add_commuting hu h hh A₀ _ (commute_scale (Commute.refl A₀) _),
      Nat.cast_succ,add_smul,one_smul,add_comm A₀]

theorem exp9_last_power (p : ℕ) (hp : 1 ≤ p) (hc : (p:R)=0)
    (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R)) (h : R) (hh : h^10=0) (A₀ : A) :
    exp9 R (h • A₀)^(p-1) = exp9 R (-(h • A₀)) := by
  rw [exp9_power hu h hh,Nat.cast_sub hp,hc,Nat.cast_one,zero_sub,neg_one_smul,smul_neg]

theorem exp9_square_power (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (n : ℕ) :
    exp9 R (h^2)^n = exp9 R ((n:R)*h^2) := by
  have e := exp9_power hu h hh h n
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,←pow_two,mul_left_comm,←pow_two] at e
  exact e

end Divided

theorem inv_map (ρ : R →+* S) (a : R) (ha : IsUnit a) :
    ρ (Ring.inverse a) = Ring.inverse (ρ a) := by
  apply (ha.map ρ).mul_left_cancel
  rw [←map_mul,Ring.mul_inverse_cancel _ ha,map_one,Ring.mul_inverse_cancel _ (ha.map ρ)]

theorem eta_map (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R)) (h : R) (ρ : R →+* S) :
    ρ (eta h) = eta (ρ h) := by
  unfold eta speed
  rw [map_mul,map_mul,inv_map ρ _ (unit384 hu)]
  simp [map_ofNat]

section Matrices

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem matrix_smul_map (ρ : R →+* S) (a : R) (A : Matrix ι ι R) :
    ρ.mapMatrix (a • A) = ρ a • ρ.mapMatrix A := by
  ext i j
  exact map_mul ρ a (A i j)

theorem exp9_map (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (ρ : R →+* S) (A : Matrix ι ι R) : ρ.mapMatrix (exp9 R A) = exp9 S (ρ.mapMatrix A) := by
  rw [exp9,map_sum,exp9]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [matrix_smul_map,inv_map ρ _ (hu i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))),
      map_natCast,map_pow]

theorem divided_map (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (ρ : R →+* S) (h : R) (W : Matrix ι ι R) :
    ρ.mapMatrix (divided h W) = divided (ρ h) (ρ.mapMatrix W) := by
  have hs : ρ (speed h) = speed (ρ h) := by
    rw [speed,map_mul,inv_map ρ _ (unit384 hu)]
    simp [speed,map_ofNat]
  rw [divided,divided,matrix_smul_map,hs,map_mul]
  congr 2
  unfold tailExp
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he := Finset.mem_range.mp hi
  rw [matrix_smul_map,inv_map ρ _ (hu (i+1) (by omega)),map_natCast,map_pow,
    matrix_smul_map,eta_map hu]

theorem divided_reduction (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (ρ : R →+* S) (hρ : ρ h = 0) (W : Matrix ι ι R) :
    ρ.mapMatrix (divided h W) = ρ.mapMatrix W := by
  rw [divided,matrix_smul_map,speed_residue hu h ρ hρ,one_smul,map_mul]
  have he : ρ.mapMatrix (tailExp R (eta h • W)) = 1 := by
    unfold tailExp
    rw [map_sum,Finset.sum_range_succ']
    have hz : ρ.mapMatrix (eta h • W) = 0 := by rw [matrix_smul_map,eta,map_mul,hρ,zero_mul,zero_smul]
    simp only [matrix_smul_map,map_pow,map_mul,hz,pow_succ,zero_mul,mul_zero,smul_zero,
      Finset.sum_const_zero,zero_add,pow_zero,Nat.factorial_one,Nat.cast_one,Ring.inverse_one,
      map_one,one_smul]
  rw [he,mul_one]

end Matrices

end

end Heisenberg.ScaledGrid
