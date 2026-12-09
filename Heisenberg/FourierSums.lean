import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Ring

/-!
Integrality in one Fourier variable. The coefficients may belong to an
arbitrary commutative ring mapping into the coefficient field. Summing
over all frequencies therefore produces a multiple of p in that ring.
-/

namespace Heisenberg.FourierSums

variable {p : ℕ} [Fact p.Prime] {D K : Type*} [CommRing D] [Field K]
  (ι : D →+* K) (ψ : AddChar (ZMod p) K)

inductive Integral : (ZMod p → K) → Prop
  | term (d : D) (j : ZMod p) : Integral (fun u => ι d * ψ (j*u))
  | plus {f g : ZMod p → K} : Integral f → Integral g → Integral (fun u => f u + g u)

variable {ι ψ}

theorem constant (d : D) : Integral ι ψ (fun _ => ι d) := by
  simpa using Integral.term (ι:=ι) (ψ:=ψ) d 0

theorem phase (j : ZMod p) : Integral ι ψ (fun u => ψ (j*u)) := by
  simpa using Integral.term (ι:=ι) (ψ:=ψ) (1:D) j

theorem Integral.neg {f : ZMod p → K} (h : Integral ι ψ f) :
    Integral ι ψ (fun u => -f u) := by
  induction h with
  | term d j => simpa using Integral.term (ι:=ι) (ψ:=ψ) (-d) j
  | plus _ _ ih jh => simpa only [neg_add] using ih.plus jh

theorem Integral.sub {f g : ZMod p → K} (h : Integral ι ψ f) (k : Integral ι ψ g) :
    Integral ι ψ (fun u => f u - g u) := by
  simpa only [sub_eq_add_neg] using h.plus k.neg

theorem Integral.mul {f g : ZMod p → K} (h : Integral ι ψ f) (k : Integral ι ψ g) :
    Integral ι ψ (fun u => f u * g u) := by
  induction h with
  | term d i =>
    induction k with
    | term e j =>
      have eq : (fun u => ι d * ψ (i*u) * (ι e * ψ (j*u))) =
          fun u => ι (d*e) * ψ ((i+j)*u) := by
        funext u
        rw [map_mul ι,add_mul,ψ.map_add_eq_mul]
        ring
      rw [eq]
      exact .term _ _
    | plus _ _ ih jh => simpa only [mul_add] using ih.plus jh
  | plus _ _ ih jh => simpa only [add_mul] using ih.plus jh

theorem sum {α : Type*} (s : Finset α) (f : α → ZMod p → K)
    (h : ∀ j, Integral ι ψ (f j)) : Integral ι ψ (fun u => ∑ j ∈ s, f j u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (ι:=ι) (ψ:=ψ) 0
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).plus ih

def ringOf (ι : D →+* K) (ψ : AddChar (ZMod p) K) : Subring (ZMod p → K) where
  carrier := { f | Integral ι ψ f }
  zero_mem' := by simpa using constant (ι:=ι) (ψ:=ψ) 0
  one_mem' := by simpa using constant (ι:=ι) (ψ:=ψ) 1
  add_mem' := Integral.plus
  mul_mem' := Integral.mul
  neg_mem' := Integral.neg

theorem Integral.total {f : ZMod p → K} (h : Integral ι ψ f)
    (ho : ∀ j, (∑ u : ZMod p, ψ (j*u)) = if j=0 then (p:K) else 0) :
    ∃ z : D, ∑ u, f u = (p:K) * ι z := by
  induction h with
  | term d j =>
    rw [←Finset.mul_sum,ho]
    by_cases hj : j=0
    · exact ⟨d,by rw [if_pos hj,mul_comm]⟩
    · exact ⟨0,by rw [if_neg hj,mul_zero,map_zero,mul_zero]⟩
  | plus _ _ ih jh =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := jh
    exact ⟨d+e,by rw [Finset.sum_add_distrib,hd,he,map_add,mul_add]⟩

end Heisenberg.FourierSums
