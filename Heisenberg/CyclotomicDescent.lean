import Heisenberg.AbelianResidue

/-!
A rational scalar which belongs to the maximal ideal after localizing a
coefficient ring reduces to zero over ℤ localized at p. The proof cancels
powers of p in ordinary integer witnesses and uses no valuation extension.
-/

namespace Heisenberg.CyclotomicDescent

open AbelianPairing

variable {p : ℕ} [hp : Fact p.Prime] {D K : Type*} [CommRing D] [Field K] [CharZero K]
  {ι : D →+* K} {ρ : D →+* ZMod p}

def Vanishes (ι : D →+* K) (ρ : D →+* ZMod p) (z : K) : Prop :=
  ∃ a b : D, ρ a ≠ 0 ∧ ρ b = 0 ∧ ι a * z = ι b

theorem zero : Vanishes ι ρ 0 := ⟨1,0,by simp,by simp,by simp⟩

theorem Vanishes.add {x y : K} (hx : Vanishes ι ρ x) (hy : Vanishes ι ρ y) :
    Vanishes ι ρ (x+y) := by
  obtain ⟨a,b,ha,hb,e⟩ := hx
  obtain ⟨c,d,hc,hd,h⟩ := hy
  refine ⟨a*c,c*b+a*d,by rw [map_mul]; exact mul_ne_zero ha hc,
    by simp [map_add,map_mul,hb,hd],?_⟩
  simp only [map_add,map_mul,←e,←h]
  ring

theorem sum {α : Type*} (s : Finset α) (f : α → K) (hf : ∀ j, Vanishes ι ρ (f j)) :
    Vanishes ι ρ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (ι:=ι) (ρ:=ρ))
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hf i).add ih

/-- Descent of the zero residue, from a rational equality with any nonzero
denominator. In particular the given denominator may be divisible by p. -/
theorem Vanishes.descend {z : K} (h : Vanishes ι ρ z) (hi : Function.Injective ι)
    (n : ℕ) (hn : n ≠ 0) (c : ℤ) (he : (n:K)*z = (c:K)) :
    Reduces z (0:ZMod p) := by
  obtain ⟨a,b,ha,hb,hz⟩ := h
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    have eq : a*(c:D) = (n:D)*b := by
      apply hi
      rw [map_mul,map_mul,map_intCast,map_natCast,←he,←hz]
      ring
    have hc : (c:ZMod p) = 0 := by
      have e := congrArg ρ eq
      rw [map_mul,map_mul,map_intCast,hb,mul_zero] at e
      exact (mul_eq_zero.mp e).resolve_left ha
    by_cases hpn : p ∣ n
    · obtain ⟨m,rfl⟩ := hpn
      obtain ⟨d,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
      have hm : m≠0 := right_ne_zero_of_mul hn
      apply ih m (by simpa only [one_mul] using
        Nat.mul_lt_mul_of_pos_right hp.out.one_lt (Nat.pos_of_ne_zero hm)) hm d
      rw [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc] at he
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) he
    · exact ⟨n,c,by simpa [ZMod.natCast_zmod_eq_zero_iff_dvd] using hpn,
        by simpa using he,by rw [mul_zero,hc]⟩

/-- The summation factor p and the extra factor p in the highest pairing
suffice whenever the determinant order is strictly below twice ramification. -/
theorem of_numerator {π δ u v w : D} {d e : ℕ} {z : K}
    (hπ : ρ π=0) (hn : ι π ≠ 0) (hpw : (p:D) = π^e*v)
    (hd : δ = π^d*u) (hu : ρ u≠0) (hlt : d < e+e)
    (hz : ι δ*z=(p:K)*ι w) : Vanishes ι ρ ((p:K)*z) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hlt.le
  have hkp : k ≠ 0 := by omega
  refine ⟨u,π^k*(v*v*w),hu,by simp [hπ,hkp],?_⟩
  apply mul_left_cancel₀ (pow_ne_zero d hn)
  have hpow : (p:K) = ι π ^ e * ι v := by
    simpa using congrArg ι hpw
  rw [hd,map_mul,map_pow] at hz
  calc
    _ = (p:K)*(ι π ^ d * ι u * z) := by ring
    _ = (ι π ^ (e+e)) * (ι v * ι v * ι w) := by rw [hz,hpow,pow_add]; ring
    _ = _ := by rw [hk,pow_add]; simp only [map_mul,map_pow]; ring

end Heisenberg.CyclotomicDescent
