import Heisenberg.TruncatedCosh
import Mathlib.Tactic.LinearCombination

namespace Heisenberg.CenteredBlock

open Heisenberg.TruncatedBCH Heisenberg.TruncatedCosh

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

noncomputable section

/-- Signed graph operator written using the two ordered exponentials, with
the order reversed in the inverse of the twisted third generator. -/
def block (h t : R) (W D : S) : S :=
  exp9 R (h • W) + exp9 R (-(h • W)) + exp9 R (h • D) + exp9 R (-(h • D)) +
  exp9 R (t*h^2) • (exp9 R (h • W)*exp9 R (h • D)) +
  exp9 R (-(t*h^2)) • (exp9 R (-(h • D))*exp9 R (-(h • W))) - (6:R) • (1:S)

private def symmExp (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (X : S) := exp9 R X + exp9 R (-X) - 2

private theorem add_scalar (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (X : S) (s t : R) :
    exp9 R (t*h^2) • exp9 R (h • X + (h^2*s) • (1:S)) =
      exp9 R (h • X + (h^2*(s+t)) • (1:S)) := by
  have hc : Commute (X+(h*s) • (1:S)) ((h*t) • (1:S)) := by
    show (X+(h*s) • (1:S))*((h*t) • (1:S)) = ((h*t) • (1:S))*(X+(h*s) • (1:S))
    rw [mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  have he := add_commuting hu h hh _ _ hc
  have shift (a : R) : h • (X+(h*a) • (1:S)) = h • X + (h^2*a) • (1:S) := by
    rw [smul_add,smul_smul,←mul_assoc,←pow_two]
  rw [shift,smul_smul,←mul_assoc,←pow_two,mul_comm (h^2) t,exp9_scalar,mul_smul_comm,mul_one,
    add_assoc,←add_smul,←mul_add,shift] at he
  exact he

private theorem third_plus (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (W D : S) (hc : D*W-W*D=1)
    (t v : R) (hv : 6*v=1-2*t) :
    exp9 R (t*h^2) • (exp9 R (h • W)*exp9 R (h • D)) =
      exp9 R (h • (W+D) + (h^2*(-3*v)) • (1:S)) := by
  have e : 2*(-3*v-t)=-1 := by linear_combination -hv
  have rel : W*D-D*W = (2*(-3*v-t)) • (1:S) := by
    rw [e,neg_smul,one_smul,←neg_sub,hc]
  rw [bch hu h hh W D _ rel,add_scalar hu h hh,sub_add_cancel]

private theorem third_minus (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (W D : S) (hc : D*W-W*D=1)
    (t v : R) (hv : 6*v=1-2*t) :
    exp9 R (-(t*h^2)) • (exp9 R (-(h • D))*exp9 R (-(h • W))) =
      exp9 R (-(h • (W+D) + (h^2*(-3*v)) • (1:S))) := by
  have e : 2*(3*v+t)=1 := by linear_combination hv
  have rel : (-D)*(-W)-(-W)*(-D) = (2*(3*v+t)) • (1:S) := by
    rw [neg_mul_neg,neg_mul_neg,hc,e,one_smul]
  rw [←neg_mul,←smul_neg,←smul_neg,bch hu h hh (-D) (-W) _ rel,add_scalar hu h hh,
    add_neg_cancel_right,←neg_add_rev,smul_neg,neg_mul 3 v,mul_neg,neg_smul]
  congr 1
  abel

private theorem block_eq (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (W D : S) (hc : D*W-W*D=1)
    (t v : R) (hv : 6*v=1-2*t) :
    block h t W D = symmExp R (h • W) + symmExp R (h • D) +
      symmExp R (h • (W+D) + (h^2*(-3*v)) • (1:S)) := by
  have h6 : (6:R) • (1:S) = (2:S)+2+2 := by
    rw [show (6:R)=((6:ℕ):R) by norm_num,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
    norm_num
  rw [block,third_plus hu h hh W D hc t v hv,third_minus hu h hh W D hc t v hv,h6]
  unfold symmExp
  abel

private theorem translate (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (W D : S) (hc : D*W-W*D=1) (v : R) :
    ∃ Q : Sˣ, (Q:S)*W=(W-(h*v) • (1:S))*(Q:S) ∧
      (Q:S)*D=(D-(h*v) • (1:S))*(Q:S) := by
  let U := exp9 R (h • ((-v) • D))
  let V := exp9 R (h • (v • W))
  have hW : U*W = (W-(h*v) • (1:S))*U := by
    have hab : ((-v) • D)*W-W*((-v) • D) = (-v) • (1:S) := by
      rw [smul_mul_assoc,mul_smul_comm,←smul_sub,hc]
    simpa only [mul_neg,neg_smul,sub_eq_add_neg,U] using shear hu h hh _ _ _ hab
  have hD : V*D = (D-(h*v) • (1:S))*V := by
    have hab : (v • W)*D-D*(v • W) = (-v) • (1:S) := by
      rw [smul_mul_assoc,mul_smul_comm,←smul_sub,←neg_sub,hc,smul_neg,neg_smul]
    simpa only [mul_neg,neg_smul,sub_eq_add_neg,V] using shear hu h hh _ _ _ hab
  have same (a : R) (A : S) : exp9 R (h • (a • A))*A = A*exp9 R (h • (a • A)) := by
    have hab : (a • A)*A-A*(a • A) = (0:R) • (1:S) := by
      rw [smul_mul_assoc,mul_smul_comm,sub_self,zero_smul]
    simpa only [mul_zero,zero_smul,add_zero] using shear hu h hh _ _ _ hab
  have hV : V*W=W*V := same _ _
  have hU : U*D=D*U := same _ _
  refine ⟨expUnit hu h hh ((-v) • D)*expUnit hu h hh (v • W),?_,?_⟩
  · change U*V*W = (W-(h*v) • (1:S))*(U*V)
    rw [mul_assoc,hV,←mul_assoc,hW,mul_assoc]
  · change U*V*D = (D-(h*v) • (1:S))*(U*V)
    have step : U*(D-(h*v) • (1:S)) = (D-(h*v) • (1:S))*U := by
      rw [mul_sub,sub_mul,hU,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
    rw [mul_assoc,hD,←mul_assoc,step,mul_assoc]

private theorem intertwine_pair (R : Type*) [CommRing R] {S : Type*} [Ring S] [Algebra R S]
    (Q A B : S) (he : A*Q=Q*B) : symmExp R A * Q = Q * symmExp R B := by
  have hn : (-A)*Q=Q*(-B) := by rw [neg_mul,mul_neg,he]
  unfold symmExp
  rw [sub_mul,add_mul,mul_sub,mul_add,exp_intertwines R A B Q he,
    exp_intertwines R (-A) (-B) Q hn,two_mul,mul_two]

/-- Simultaneous translation of the two generators, after the exact finite
BCH identity. The conjugating element is a unit in the original algebra. -/
theorem centered (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^10=0) (W D : S) (hc : D*W-W*D=1) (t v : R) (hv : 6*v=1-2*t) :
    ∃ Q : Sˣ, block h t W D * (Q:S) =
      (Q:S) * (paired W h v + paired D h v + paired (-(W+D)) h v) := by
  obtain ⟨Q,hW,hD⟩ := translate hu h hh W D hc v
  have simple (A : S) (hA : (Q:S)*A=(A-(h*v) • (1:S))*(Q:S)) :
      symmExp R (h • A) * (Q:S) = (Q:S) * paired A h v := by
    apply intertwine_pair R (Q:S) (h • A) (h • A + (h^2*v) • (1:S))
    simp only [mul_add,mul_smul_comm,hA,sub_mul,smul_mul_assoc,one_mul,smul_sub,mul_one]
    module
  have sum : symmExp R (h • (W+D)+(h^2*(-3*v)) • (1:S)) * (Q:S) =
      (Q:S) * paired (-(W+D)) h v := by
    have he : (h • (W+D)+(h^2*(-3*v)) • (1:S)) * (Q:S) =
        (Q:S) * (-(h • (-(W+D))+(h^2*v) • (1:S))) := by
      simp only [smul_add,smul_neg,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
        one_mul,mul_one,mul_neg,hW,hD,sub_mul]
      module
    rw [intertwine_pair R _ _ _ he]
    unfold paired symmExp
    dsimp only
    rw [neg_neg,add_comm]
  refine ⟨Q,?_⟩
  rw [block_eq hu h hh W D hc t v hv,add_mul,add_mul,simple W hW,simple D hD,sum,
    mul_add,mul_add]

/-- The translated signed block over a base with h⁹=0. The right side is
the seven explicit operators acting through the original lattice. -/
theorem scaled_block (hu : ∀ i : ℕ, i ≤ 9 → IsUnit (i.factorial:R))
    (h : R) (hh : h^9=0) (W D : S) (hc : D*W-W*D=1) (t v : R) (hv : 6*v=1-2*t) :
    ∃ Q : Sˣ, (20160:R) • block h t W D * (Q:S) =
      (Q:S) * (∑ j ∈ Finset.range 7, h^(j+2) • scaledJet W D (-(W+D)) v j) := by
  obtain ⟨Q,e⟩ := centered hu h (pow_eq_zero_of_le (by decide : 9≤10) hh) W D hc t v hv
  refine ⟨Q,?_⟩
  rw [smul_mul_assoc,e,←mul_smul_comm,three_directions hu h v hh]

end
end Heisenberg.CenteredBlock
