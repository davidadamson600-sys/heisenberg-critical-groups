import Heisenberg.GridBase
import Heisenberg.Oscillator
import Mathlib.Algebra.GeomSum
import Mathlib.RingTheory.Henselian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Heisenberg.SpectralLattice

open Polynomial

variable {R : Type*} [CommRing R]

/-- An integral projector and an integral complementary inverse at a lifted eigenvalue. -/
structure Split {S : Type*} [Ring S] (L r : S) (P T : S) : Prop where
  projector : P*P=P
  eigen : L*P=r*P
  eigen_right : P*L=r*P
  complement : L*T=1-P
  complement_right : T*L=1-P
  orthogonal : P*T=0

private theorem quotient_split {C : Type*} [CommRing C] (L r G U V h k : C)
    (ann : (L-r)*G=0) (diff : (L-r)*h=G-U) (atZero : L*k=G-V)
    (u v : C) (uu : u*U=1) (vv : v*V=1) :
    Split L r (u*G) (-v*k*(1-u*G)) := by
  have h1 : G*(u*G-1)=0 := by
    calc G*(u*G-1)=u*(G*(G-U)) := by linear_combination G*uu
         _=u*h*((L-r)*G) := by rw [←diff]; ring
         _=0 := by rw [ann,mul_zero]
  have he : L*(u*G) = r*(u*G) := by linear_combination u*ann
  have hi : (u*G)*(u*G)=u*G := by linear_combination u*h1
  have hc : L*(-v*k*(1-u*G)) = 1-u*G := by
    calc L*(-v*k*(1-u*G)) = -(v*(G-V))*(1-u*G) := by rw [←atZero]; ring
         _=1-u*G := by linear_combination v*h1+(1-u*G)*vv
  exact ⟨hi,he,(mul_comm _ _).trans he,hc,(mul_comm _ _).trans hc,by linear_combination (v*k)*hi⟩

/-- A polynomial construction in the original coefficient ring, valid even when the
operator is a noncommutative endomorphism. The complementary inverse needs only the
simple lifted factor and a unit value of its cofactor at zero. -/
theorem integral_projector {S : Type*} [Ring S] [Algebra R S]
    (L : S) (r : R) (g : R[X]) (ann : aeval L ((X-C r)*g) = 0)
    (hr : IsUnit (g.eval r)) (h0 : IsUnit (g.eval 0)) :
    ∃ P T : S, Split L (algebraMap R S r) P T := by
  obtain ⟨u,hu⟩ := hr
  obtain ⟨v,hv⟩ := h0
  let I : Ideal R[X] := Ideal.span { (X-C r)*g }
  let q := Ideal.Quotient.mk I
  let ev : R[X] →+* S := (aeval (R := R) L).toRingHom
  let lift : (R[X] ⧸ I) →+* S := Ideal.Quotient.lift I ev (by
    intro f hf
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul,show ev ((X-C r)*g)=0 from ann,zero_mul])
  let c : R →+* (R[X] ⧸ I) := q.comp C
  have ca : (q X-c r)*q g=0 := by
    change (q X-q (C r))*q g=0
    rw [←map_sub,←map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  obtain ⟨h,hh⟩ := (dvd_iff_isRoot (a := r) (p := g-C (g.eval r))).mpr (by simp [IsRoot.def])
  have ch : (q X-c r)*q h=q g-c (g.eval r) := by
    change (q X-q (C r))*q h=q g-q (C _)
    rw [←map_sub,←map_mul,←map_sub,hh]
  have cz : q X*q g.divX=q g-c (g.eval 0) := by
    have hx := congrArg q (divX_mul_X_add g)
    rw [map_add,map_mul] at hx
    change _ = _ - q _
    rw [←coeff_zero_eq_eval_zero,mul_comm]
    exact eq_sub_of_add_eq hx
  have cu : c (↑u⁻¹:R)*c (g.eval r)=1 := by rw [←hu,←map_mul]; simp
  have cv : c (↑v⁻¹:R)*c (g.eval 0)=1 := by rw [←hv,←map_mul]; simp
  obtain ⟨a,b,d,e,f,h⟩ := quotient_split _ _ _ _ _ _ _ ca ch cz _ _ cu cv
  refine ⟨lift (c (↑u⁻¹:R)*q g),lift (-(c (↑v⁻¹:R))*q g.divX*(1-c (↑u⁻¹:R)*q g)),?_⟩
  have xl : lift (q X) = L := by change (aeval (R := R) L) X=L; simp
  have rl : lift (c r) = algebraMap R S r := by change (aeval L) (C r) = _; simp
  constructor
  · simpa only [map_mul] using congrArg lift a
  · simpa only [map_mul,xl,rl] using congrArg lift b
  · simpa only [map_mul,xl,rl] using congrArg lift d
  · simpa only [map_mul,map_sub,map_one,xl] using congrArg lift e
  · simpa only [map_mul,map_sub,map_one,xl] using congrArg lift f
  · simpa only [map_mul,map_zero] using congrArg lift h

/-- This applies on an integral free lattice directly, by Cayley-Hamilton there. -/
theorem matrix_projector {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)
    (r : R) (g : R[X]) (hf : A.charpoly = (X-C r)*g)
    (hr : IsUnit (g.eval r)) (h0 : IsUnit (g.eval 0)) :
    ∃ P T : Matrix ι ι R, Split A (algebraMap R (Matrix ι ι R) r) P T :=
  integral_projector A r g (hf ▸ A.aeval_self_charpoly) hr h0

/-- A simple zero eigenvalue after reduction lifts to an integral spectral projector
and an integral inverse on its complementary summand. -/
theorem hensel_projector_det [HenselianLocalRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R)
    (hzero : IsLocalRing.residue R (A.charpoly.eval 0) = 0)
    (hsimple : IsLocalRing.residue R (A.charpoly.derivative.eval 0) ≠ 0) :
    ∃ (r : R) (P T : Matrix ι ι R), IsLocalRing.residue R r = 0 ∧
      Split A (algebraMap R (Matrix ι ι R) r) P T ∧ (∃ u : R, IsUnit u ∧ A.det = r*u) := by
  let ρ := IsLocalRing.residue R
  obtain ⟨r,hr,hrr⟩ := HenselianLocalRing.is_henselian A.charpoly A.charpoly_monic 0
    ((IsLocalRing.residue_eq_zero_iff _).mp hzero)
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hsimple)
  have hρ : ρ r = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr (by simpa using hrr)
  have eqeval (f : R[X]) : ρ (f.eval r) = ρ (f.eval 0) := by
    rw [←eval₂_hom,←eval₂_hom,hρ,map_zero]
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hr
  have hd : A.charpoly.derivative.eval r = g.eval r := by simp [hg,derivative_mul]
  have hu : ρ (g.eval r) ≠ 0 := by rw [←hd,eqeval]; exact hsimple
  have hu₀ : IsUnit (g.eval 0) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ((eqeval g) ▸ hu)
  obtain ⟨P,T,h⟩ := matrix_projector A r g hg ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hu) hu₀
  refine ⟨r,P,T,hρ,h,-((-1:R)^Fintype.card ι * g.eval 0),?_,?_⟩
  · exact (((isUnit_one.neg).pow _).mul hu₀).neg
  · rw [Matrix.det_eq_sign_charpoly_coeff,coeff_zero_eq_eval_zero,hg,eval_mul,eval_sub,eval_X,eval_C]
    ring

theorem hensel_projector [HenselianLocalRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R)
    (hzero : IsLocalRing.residue R (A.charpoly.eval 0) = 0)
    (hsimple : IsLocalRing.residue R (A.charpoly.derivative.eval 0) ≠ 0) :
    ∃ (r : R) (P T : Matrix ι ι R), IsLocalRing.residue R r = 0 ∧
      Split A (algebraMap R (Matrix ι ι R) r) P T := by
  obtain ⟨r,P,T,hr,hs,_⟩ := hensel_projector_det A hzero hsimple
  exact ⟨r,P,T,hr,hs⟩

/-- For a diagonal residual oscillator with one zero level, the reduced projector
is the coordinate projection onto that level. -/
theorem residual_projector {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    (d : ι → k) (m : ι) (hm : d m = 0) (hd : ∀ i, i ≠ m → d i ≠ 0)
    (P T : Matrix ι ι k) (h : Split (Matrix.diagonal d) 0 P T) :
    P = Matrix.diagonal (fun i => if i=m then 1 else 0) := by
  ext i j
  by_cases hi : i=m
  · subst i
    have hc := congrArg (fun M : Matrix ι ι k => M m j) h.complement
    simp [Matrix.diagonal_mul,hm] at hc
    simpa [Matrix.diagonal_apply, Matrix.one_apply] using (sub_eq_zero.mp hc.symm).symm
  · have he := congrArg (fun M : Matrix ι ι k => M i j) h.eigen
    simp only [Matrix.diagonal_mul,zero_mul,Matrix.zero_apply] at he
    have hz := (mul_eq_zero.mp he).resolve_left (hd i hi)
    simpa [Matrix.diagonal_apply,hi] using hz

/-- The inverse of a scalar multiple of the operator has two distinct denominator
bounds, one per integral summand. -/
theorem inverse_formula {K S : Type*} [Field K] [Ring S] [Algebra K S]
    (L P T : S) (a r : K) (ha : a ≠ 0) (hr : r ≠ 0)
    (h : Split L (algebraMap K S r) P T) :
    (a • L)*((a*r)⁻¹ • P+a⁻¹ • T) = 1 ∧
      ((a*r)⁻¹ • P+a⁻¹ • T)*(a • L) = 1 := by
  have he : L*P=r • P := by simpa [Algebra.smul_def] using h.eigen
  have hf : P*L=r • P := by simpa [Algebra.smul_def] using h.eigen_right
  constructor
  · rw [mul_add, smul_mul_assoc, mul_smul_comm, he, smul_smul, smul_smul, smul_mul_assoc,
        mul_smul_comm, h.complement, smul_smul]
    simp [ha,hr,mul_assoc,mul_left_comm,mul_comm]
  · rw [add_mul, smul_mul_assoc, mul_smul_comm, hf, smul_smul, smul_smul, smul_mul_assoc,
        mul_smul_comm, h.complement_right, smul_smul]
    simp [ha,hr,mul_assoc,mul_left_comm,mul_comm]

private theorem diagonal_charpoly {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] (d : ι → k) :
    (Matrix.diagonal d).charpoly = ∏ i, (X-C (d i)) := by
  have h : (Matrix.diagonal d).charmatrix = Matrix.diagonal (fun i => X-C (d i)) := by
    ext i j : 1
    by_cases e : i=j <;> simp [Matrix.charmatrix_apply, Matrix.diagonal_apply,e]
  rw [Matrix.charpoly,h,Matrix.det_diagonal]

theorem Split.map {S U : Type*} [Ring S] [Ring U] {L r P T : S}
    (h : Split L r P T) (f : S →+* U) : Split (f L) (f r) (f P) (f T) where
  projector := by rw [←map_mul,h.projector]
  eigen := by rw [←map_mul,h.eigen,map_mul]
  eigen_right := by rw [←map_mul,h.eigen_right,map_mul]
  complement := by rw [←map_mul,h.complement,map_sub,map_one]
  complement_right := by rw [←map_mul,h.complement_right,map_sub,map_one]
  orthogonal := by rw [←map_mul,h.orthogonal,map_zero]

/-- In any integral basis lifting the oscillator eigenbasis, Hensel's lemma
gives an integral projector with exactly the middle coordinate as its reduction. -/
theorem oscillator_lift_det [HenselianLocalRing R] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) (IsLocalRing.ResidueField R)] (hp : 5 ≤ p)
    (κ : IsLocalRing.ResidueField R) (hκ : κ ≠ 0) (A : Matrix (ZMod p) (ZMod p) R)
    (hA : A.map (IsLocalRing.residue R) = Matrix.diagonal (oscillatorValue (p:=p) κ)) :
    ∃ (r : R) (P T : Matrix (ZMod p) (ZMod p) R), IsLocalRing.residue R r = 0 ∧
      Split A (algebraMap R _ r) P T ∧ P.map (IsLocalRing.residue R) =
        Matrix.diagonal (fun i => if i=middle p then 1 else 0) ∧
      (∃ u : R, IsUnit u ∧ A.det = r*u) := by
  let ρ := IsLocalRing.residue R
  let d := oscillatorValue (p:=p) κ
  let m := middle p
  have hm : d m=0 := (oscillator_zero_iff hp hκ _).mpr rfl
  have hd (i : ZMod p) (hi : i≠m) : d i≠0 := fun h => hi ((oscillator_zero_iff hp hκ i).mp h)
  let Q := ∏ i ∈ Finset.univ.erase m, (X-C (d i))
  have hf : A.charpoly.map ρ = X*Q := by
    rw [←Matrix.charpoly_map,hA,diagonal_charpoly]
    change (∏ i, (X-C (d i))) = X*Q
    rw [←Finset.mul_prod_erase Finset.univ (fun i => X-C (d i)) (Finset.mem_univ m),hm]
    simp [Q]
  have hQ : Q.eval 0 ≠ 0 := by
    dsimp only [Q]
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by simpa using hd i (Finset.mem_erase.mp hi).1
  have eva (f : R[X]) : ρ (f.eval 0) = (f.map ρ).eval 0 := by
    rw [eval_map,←map_zero ρ,eval₂_hom]
  have hzero : ρ (A.charpoly.eval 0)=0 := by rw [eva,hf]; simp
  have hsimple : ρ (A.charpoly.derivative.eval 0)≠0 := by
    rw [eva,←derivative_map,hf,derivative_mul]
    simpa using hQ
  obtain ⟨r,P,T,hr,h,hdet⟩ := hensel_projector_det A hzero hsimple
  refine ⟨r,P,T,hr,h,?_,hdet⟩
  let F := RingHom.mapMatrix (m:=ZMod p) ρ
  have hs := h.map F
  have hFr : F (algebraMap R _ r)=0 := by
    ext i j
    by_cases hij : i=j <;> simp [F,RingHom.mapMatrix_apply,Matrix.algebraMap_matrix_apply,hij,ρ,hr]
  rw [hFr] at hs
  change Split (A.map ρ) 0 (P.map ρ) (T.map ρ) at hs
  rw [hA] at hs
  exact residual_projector d m hm hd _ _ hs

theorem oscillator_lift [HenselianLocalRing R] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) (IsLocalRing.ResidueField R)] (hp : 5 ≤ p)
    (κ : IsLocalRing.ResidueField R) (hκ : κ ≠ 0) (A : Matrix (ZMod p) (ZMod p) R)
    (hA : A.map (IsLocalRing.residue R) = Matrix.diagonal (oscillatorValue (p:=p) κ)) :
    ∃ (r : R) (P T : Matrix (ZMod p) (ZMod p) R), IsLocalRing.residue R r = 0 ∧
      Split A (algebraMap R _ r) P T ∧ P.map (IsLocalRing.residue R) =
        Matrix.diagonal (fun i => if i=middle p then 1 else 0) := by
  obtain ⟨r,P,T,hr,hs,hP,_⟩ := oscillator_lift_det hp κ hκ A hA
  exact ⟨r,P,T,hr,hs,hP⟩

end Heisenberg.SpectralLattice
