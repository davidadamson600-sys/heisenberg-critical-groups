import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Precision changes for the integral grid

Cancellation in the ground domain gives a map between truncated rings
that loses the exact number of powers of the parameter cancelled.
-/

namespace Heisenberg.ScaledGrid

variable {R : Type*} [CommRing R]

abbrev cut (h : R) (n : ℕ) : Ideal R := Ideal.span {h^n}

abbrev Jet (h : R) (n : ℕ) := R ⧸ cut h n

abbrev reduce (h : R) (n : ℕ) : R →+* Jet h n := Ideal.Quotient.mk _

theorem reduce_pow (h : R) (n : ℕ) : (reduce h n h)^n = 0 := by
  rw [←map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem reduce_eq (h : R) (n : ℕ) (x y : R) :
    reduce h n x = reduce h n y ↔ h^n ∣ x-y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

def lowerPrecision (h : R) {n m : ℕ} (hn : n ≤ m) : Jet h m →+* Jet h n :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow h hn))

@[simp] theorem lowerPrecision_reduce (h : R) {n m : ℕ} (hn : n ≤ m) (x : R) :
    lowerPrecision h hn (reduce h m x) = reduce h n x := rfl

theorem cancel_jet [IsDomain R] {h : R} (hh : h ≠ 0) (n d : ℕ)
    (x y : Jet h (n+d))
    (e : (reduce h (n+d) h)^d * x = (reduce h (n+d) h)^d * y) :
    lowerPrecision h (Nat.le_add_right n d) x = lowerPrecision h (Nat.le_add_right n d) y := by
  obtain ⟨a,rfl⟩ := (Ideal.Quotient.mk_surjective (I:=cut h (n+d))) x
  obtain ⟨b,rfl⟩ := (Ideal.Quotient.mk_surjective (I:=cut h (n+d))) y
  change (reduce h (n+d) h)^d * reduce h (n+d) a =
      (reduce h (n+d) h)^d * reduce h (n+d) b at e
  rw [←map_pow,←map_mul,←map_mul,reduce_eq,←mul_sub,pow_add,mul_comm (h^n)] at e
  exact (reduce_eq h n a b).mpr ((mul_dvd_mul_iff_left (pow_ne_zero d hh)).mp e)

theorem cancel_one_jet [IsDomain R] {h : R} (hh : h ≠ 0) (n : ℕ)
    (x y : Jet h (n+1)) (e : reduce h (n+1) h * x = reduce h (n+1) h * y) :
    lowerPrecision h (Nat.le_add_right n 1) x = lowerPrecision h (Nat.le_add_right n 1) y :=
  cancel_jet hh n 1 x y (by simpa only [pow_one] using e)

end Heisenberg.ScaledGrid
