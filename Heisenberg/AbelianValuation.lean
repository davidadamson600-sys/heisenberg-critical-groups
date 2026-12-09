import Heisenberg.CyclotomicTrace
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Matrix.Notation
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Regular.Basic

namespace Heisenberg.AbelianValuation

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

def directions (u v : ZMod p) : Fin 6 → ZMod p := ![u,-u,v,-v,u+v,-(u+v)]

/-- The actual Fourier eigenvalue polynomial in Y = ζ−1 for the signed abelian Laplacian. -/
noncomputable def poly (u v : ZMod p) : ℤ[X] :=
  (∑ i : Fin 6, (X+1)^(directions u v i).val) - 6

def Q (u v : ZMod p) : ZMod p := u^2+u*v+v^2

private def fall {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 1
  | j+1 => fall x j * (x-j)

private theorem fall_eq {R : Type*} [CommRing R] (x : R) (j : ℕ) :
    fall x j = (descPochhammer R j).eval x := by
  induction j with
  | zero => simp [fall]
  | succ j ih => simp [fall,ih,descPochhammer_succ_right]

private theorem fact_choose (x : ZMod p) (j : ℕ) :
    (j.factorial : ZMod p) * (x.val.choose j : ZMod p) = fall x j := by
  rw [fall_eq,← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose,
    ← descPochhammer_eval_eq_descFactorial, ZMod.natCast_zmod_val]

theorem constant_zero (u v : ZMod p) : (poly u v).coeff 0 = 0 := by
  simp [poly,finset_sum_coeff,coeff_X_add_one_pow]

private theorem scaled_coeff (u v : ZMod p) (j : ℕ) (hj : j ≠ 0) :
    (j.factorial : ZMod p) * ((poly u v).coeff j : ZMod p) = ∑ i : Fin 6, fall (directions u v i) j := by
  have hc : (6 : ℤ[X]).coeff j = 0 := by
    rw [show (6 : ℤ[X]) = C 6 by norm_num, coeff_C]; simp [hj, Ne.symm hj]
  simp [poly,finset_sum_coeff,coeff_X_add_one_pow,hc,Finset.mul_sum,fact_choose]

/-- The first six scaled coefficients in the residue field. -/
theorem coefficients (u v : ZMod p) :
    let c := fun j : ℕ => (j.factorial : ZMod p) * ((poly u v).coeff j : ZMod p)
    c 1 = 0 ∧ c 2 = 4*Q u v ∧ c 3 = -12*Q u v ∧
    c 4 = 4*(Q u v)^2+44*Q u v ∧ c 5 = -40*(Q u v)^2-200*Q u v ∧
    c 6 = 4*(Q u v)^3 + 6*u^2*v^2*(u+v)^2 + 340*(Q u v)^2+1096*Q u v := by
  dsimp only
  rw [scaled_coeff _ _ 1 (by decide), scaled_coeff _ _ 2 (by decide),
    scaled_coeff _ _ 3 (by decide), scaled_coeff _ _ 4 (by decide),scaled_coeff _ _ 5 (by decide),
    scaled_coeff _ _ 6 (by decide)]
  simp [directions,Fin.sum_univ_succ,fall,Q]
  constructor <;> (try constructor) <;> (try constructor) <;> (try constructor) <;> (try constructor) <;> ring

/-- Low coefficients divisible by p contribute zero to the initial residue whenever the
required degree is strictly smaller than the ramification degree. -/
private theorem divide_low {D : Type*} [CommRing D] (ρ : D →+* ZMod p) (π w : D) (e : ℕ)
    (hπ : ρ π = 0) (hpe : (p : D) = π^e * w)
    (d : ℕ) (hd : d < e) (f : ℤ[X]) (h : ∀ j < d, (p:ℤ) ∣ f.coeff j) :
    ∃ a : D, f.eval₂ (Int.castRingHom D) π = π^d*a ∧ ρ a = (f.coeff d : ZMod p) := by
  let E := eval₂RingHom (Int.castRingHom D) π
  induction d generalizing f with
  | zero =>
    refine ⟨E f, by simp [E], ?_⟩
    have ht := congrArg ρ (congrArg E (divX_mul_X_add f))
    have hX : E X = π := by simp [E]
    have hC (x : ℤ) : E (C x) = (x:D) := eval₂_C _ _
    simp only [map_mul,map_add,hX,hC,hπ,mul_zero,zero_add,map_intCast] at ht
    exact ht.symm
  | succ d ih =>
    obtain ⟨a,ha,hr⟩ := ih (by omega) f.divX (by
      intro j hj; rw [coeff_divX]; exact h _ (by omega))
    obtain ⟨k,hk⟩ := h 0 (by omega)
    let b := π^(e-(d+1))*w*(k:D)
    refine ⟨a+b,?_,?_⟩
    · have hx := congrArg E (divX_mul_X_add f)
      have hpw : π^e = π^(d+1)*π^(e-(d+1)) := by
        rw [←pow_add]; congr 1; omega
      simp only [map_add,map_mul,show E X=π by simp [E],
        show ∀ r, E (C r) = (r:D) from fun r => by simp [E]] at hx
      change E _ = _ at ha ⊢
      rw [←hx,ha,hk,Int.cast_mul,Int.cast_natCast,hpe,hpw]
      dsimp [b]
      ring
    · simpa [b,hπ,Nat.sub_ne_zero_of_lt hd,coeff_divX] using hr

def eigenvalue {D : Type*} [CommRing D] (ζ : D) (u v : ZMod p) : D :=
  (∑ i : Fin 6, ζ^(directions u v i).val) - 6

theorem evaluate (u v : ZMod p) {D : Type*} [CommRing D] (ζ : D) :
    (poly u v).eval₂ (Int.castRingHom D) (ζ-1) = eigenvalue ζ u v := by
  let E := eval₂RingHom (Int.castRingHom D) (ζ-1)
  change E _ = _
  simp only [poly,map_sub,map_sum,map_pow,map_add,map_one,
    show E X = ζ-1 by simp [E], sub_add_cancel]
  simp only [eigenvalue,map_ofNat]

/-- Exact divisibility by the dth power in the integral ring. -/
def ExactPower {D : Type*} [CommRing D] (π x : D) (d : ℕ) : Prop :=
  π^d ∣ x ∧ ¬ π^(d+1) ∣ x

private theorem exact_from_coeff {D : Type*} [CommRing D]
    (ρ : D →+* ZMod p) (ζ : D) (hζ : IsLeftRegular (ζ-1)) (hρ : ρ ζ = 1)
    (hroot : (∑ i ∈ range p, ζ^i) = 0)
    (f : ℤ[X]) (d : ℕ) (hd₀ : 0 < d) (hd : d ≤ p-1)
    (h₀ : f.coeff 0 = 0) (h : ∀ j, 0 < j → j < d → (p:ℤ) ∣ f.coeff j)
    (htop : (f.coeff d : ZMod p) ≠ 0) :
    ExactPower (ζ-1) (f.eval₂ (Int.castRingHom D) (ζ-1)) d := by
  obtain ⟨U,hU⟩ := CyclotomicTrace.ramification_witness p (Int.castRingHom D)
  let w := U.eval₂ (Int.castRingHom D) ζ
  have hpe : (p:D) = (ζ-1)^(p-1)*w := by rw [hU ζ hroot,mul_comm]
  have hr : ρ (ζ-1) = 0 := by simp [hρ]
  obtain ⟨a,ha,har⟩ := divide_low ρ (ζ-1) w (p-1) hr hpe (d-1) (by omega) f.divX (by
    intro j hj; rw [coeff_divX]; exact h _ (by omega) (by omega))
  have hpred : (d-1)+1 = d := by omega
  rw [coeff_divX,hpred] at har
  let E := eval₂RingHom (Int.castRingHom D) (ζ-1)
  have hx := congrArg E (divX_mul_X_add f)
  simp only [map_add,map_mul,h₀,C_0,map_zero,add_zero,show E X=ζ-1 by simp [E]] at hx
  change E _ = _ at ha
  have he : E f = (ζ-1)^d * a := by
    have heq : (ζ-1)^d = (ζ-1)^(d-1) * (ζ-1) := by rw [← pow_succ,hpred]
    rw [←hx,ha,heq]
    ring
  refine ⟨⟨a,he⟩,?_⟩
  rintro ⟨c,hc⟩
  change E f = _ at hc
  rw [he,pow_succ,mul_assoc] at hc
  have hc' := (hζ.pow d) hc
  apply htop
  rw [←har,hc',map_mul,hr,zero_mul]

private theorem dvd_from_scaled (f : ℤ[X]) (j : ℕ) (hj : j < p)
    (h : (j.factorial : ZMod p) * (f.coeff j : ZMod p) = 0) : (p:ℤ) ∣ f.coeff j := by
  have hfac : (j.factorial : ZMod p) ≠ 0 := fun hz =>
    (Nat.not_le_of_lt hj) ((Fact.out : p.Prime).dvd_factorial.mp ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz))
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp h).resolve_left hfac)

theorem ordinary {D : Type*} [CommRing D] (hp : 5 ≤ p)
    (ρ : D →+* ZMod p) (ζ : D) (hζ : IsLeftRegular (ζ-1)) (hρ : ρ ζ = 1)
    (hroot : (∑ i ∈ range p, ζ^i) = 0) (u v : ZMod p) (hq : Q u v ≠ 0) :
    ExactPower (ζ-1) (eigenvalue ζ u v) 2 := by
  rw [← evaluate]
  obtain ⟨h₁,h₂,_⟩ := coefficients u v
  refine exact_from_coeff ρ ζ hζ hρ hroot _ _ (by decide) (by omega) (constant_zero u v) ?_ ?_
  · intro j hj₀ hj
    have hj' : j=1 := by omega
    subst j; exact dvd_from_scaled _ _ (by omega) h₁
  · intro hz
    have h4 : (4 : ZMod p) ≠ 0 := by
      change ((4:ℕ) : ZMod p) ≠ 0
      rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact mul_ne_zero h4 hq (by simpa [hz] using h₂.symm)

private theorem no_iso_five : ∀ a b : ZMod 5, a^2+a*b+b^2=0 → a=0 ∧ b=0 := by decide

theorem isotropic {D : Type*} [CommRing D] (hp : 5 ≤ p)
    (ρ : D →+* ZMod p) (ζ : D) (hζ : IsLeftRegular (ζ-1)) (hρ : ρ ζ = 1)
    (hroot : (∑ i ∈ range p, ζ^i) = 0) (u v : ZMod p) (hq : Q u v = 0)
    (hn : ¬ (u=0 ∧ v=0)) : ExactPower (ζ-1) (eigenvalue ζ u v) 6 := by
  have h7 : 7 ≤ p := by
    by_contra! h
    have h56 : p = 5 ∨ p = 6 := by omega
    rcases h56 with rfl|rfl
    · exact hn (no_iso_five u v hq)
    · exact (by decide : ¬ Nat.Prime 6) Fact.out
  have hu : u ≠ 0 := by
    rintro rfl
    exact hn ⟨rfl,by simpa [Q] using hq⟩
  have hv : v ≠ 0 := by
    rintro rfl
    exact hn ⟨by simpa [Q] using hq,rfl⟩
  have huv : u+v ≠ 0 := by
    intro h
    have hz : u^2=0 := by unfold Q at hq; linear_combination hq-v*h
    exact hu ((pow_eq_zero_iff (by decide : 2≠0)).mp hz)
  have h6 : (6 : ZMod p) ≠ 0 := by
    change ((6:ℕ) : ZMod p) ≠ 0
    rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := coefficients u v
  simp [hq] at h₂ h₃ h₄ h₅ h₆
  rw [←evaluate]
  refine exact_from_coeff ρ ζ hζ hρ hroot _ _ (by decide) (by omega) (constant_zero u v) ?_ ?_
  · intro j hj hj'
    apply dvd_from_scaled _ j (by omega)
    have options : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases options with rfl|rfl|rfl|rfl|rfl
    · exact h₁
    · simpa using h₂
    · simpa using h₃
    · simpa using h₄
    · simpa using h₅
  · intro hz
    have prodne : 6*u^2*v^2*(u+v)^2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h6 (pow_ne_zero _ hu)) (pow_ne_zero _ hv)) (pow_ne_zero _ huv)
    exact prodne (by simpa only [hz,mul_zero] using h₆.symm)

/-- Integral presentation of the prime cyclotomic order. -/
noncomputable def geom (p : ℕ) : ℤ[X] := ∑ i ∈ range p, X^i
noncomputable def geomIdeal (p : ℕ) : Ideal ℤ[X] := Ideal.span {geom p}
abbrev Order (p : ℕ) := ℤ[X] ⧸ geomIdeal p
noncomputable def root (p : ℕ) : Order p := Ideal.Quotient.mk (geomIdeal p) X

private theorem geom_eval_one (p : ℕ) : (geom p).eval 1 = (p:ℤ) := by
  simp [geom,eval_finset_sum]

/-- Reduction at the prime above p. -/
noncomputable def residue (p : ℕ) : Order p →+* ZMod p :=
  Ideal.Quotient.lift _ (eval₂RingHom (Int.castRingHom (ZMod p)) 1) (by
    intro f hf
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul]
    have hz : (eval₂RingHom (Int.castRingHom (ZMod p)) 1) (geom p) = 0 := by
      simp [geom,eval₂_finset_sum]
    rw [hz,zero_mul])

theorem residue_root (p : ℕ) : residue p (root p) = 1 := by
  simp [residue,root]

theorem root_relation (p : ℕ) : (∑ i ∈ range p, (root p)^i) = 0 := by
  have hz := (Ideal.Quotient.eq_zero_iff_mem (I := geomIdeal p)).mpr
    (Ideal.mem_span_singleton_self (geom p))
  simpa [geom,root] using hz

/-- Multiplication by the uniformizer is injective. Cancelling X−1 in ℤ[X] suffices. -/
theorem uniformizer_regular (p : ℕ) [hprime : Fact p.Prime] : IsLeftRegular (root p-1) := by
  intro x y h
  obtain ⟨a,rfl⟩ := (Ideal.Quotient.mk_surjective (I := geomIdeal p)) x
  obtain ⟨b,rfl⟩ := (Ideal.Quotient.mk_surjective (I := geomIdeal p)) y
  let q := Ideal.Quotient.mk (geomIdeal p)
  change (q X-1)*q a = (q X-1)*q b at h
  have hz : q ((X-1)*(a-b)) = 0 := by
    rw [map_mul,map_sub,map_one,map_sub,mul_sub,h,sub_self]
  obtain ⟨g,hg⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hz)
  have he : (p:ℤ)*g.eval 1 = 0 := by
    have hh := congrArg (Polynomial.eval 1) hg
    simpa [geom_eval_one] using hh.symm
  have hg' := (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr hprime.out.ne_zero)
  obtain ⟨c,hc⟩ := (dvd_iff_isRoot (a := (1:ℤ)) (p := g)).mpr hg'
  rw [C_1] at hc
  rw [hc] at hg
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨c,?_⟩
  apply mul_left_cancel₀ (show (X-1 : ℤ[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1:ℤ))
  calc (X-1)*(a-b) = geom p*((X-1)*c) := hg
       _ = (X-1)*(geom p*c) := by ring

/-- The signed abelian eigenvalue has exact uniformizer order two or six for every
nontrivial abelian character, in the integral cyclotomic order itself. -/
theorem eigenvalue_order {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (u v : ZMod p)
    (h : ¬ (u=0 ∧ v=0)) :
    ExactPower (root p-1) (eigenvalue (root p) u v) (if Q u v=0 then 6 else 2) := by
  split_ifs with hq
  · exact isotropic hp (residue p) (root p) (uniformizer_regular p) (residue_root p)
      (root_relation p) u v hq h
  · exact ordinary hp (residue p) (root p) (uniformizer_regular p) (residue_root p)
      (root_relation p) u v hq

/-- These polynomials evaluate to the eigenvalues on the abelian characters of
the six-regular graph. The minus sign comes from the choice of signed Laplacian. -/
theorem graph_character_action {K : Type*} [Field K] (hp : 5 ≤ p) (t u v : ZMod p)
    (ψ : AddChar (ZMod p) K) (a : Vertex p) :
    (Fourier.scalarLap t).mulVec (fun b : Vertex p => ψ (u*b.1+v*b.2.1)) a =
      -eigenvalue (ψ 1) u v * ψ (u*a.1+v*a.2.1) := by
  have powChar (z : ZMod p) : ψ 1 ^ z.val = ψ z := by
    rw [← ψ.map_nsmul_eq_pow]; simp [nsmul_eq_mul]
  obtain ⟨x,y,z⟩ := a
  rw [Fourier.scalarLap_apply hp]
  simp [eigenvalue,powChar,directions,Fin.sum_univ_succ,six,stepA,stepB,stepC,
    backA,backB,backC,sub_eq_add_neg,mul_add,AddChar.map_add_eq_mul]
  ring

end Heisenberg.AbelianValuation
