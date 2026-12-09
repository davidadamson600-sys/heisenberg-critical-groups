import Heisenberg.Arithmetic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.IntervalCases
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Units

namespace Heisenberg

def normForm {R : Type*} [CommRing R] (u v : R) : R := u^2+u*v+v^2

theorem abelian_moments {R : Type*} [CommRing R] (u v : R) :
    u^2+v^2+(u+v)^2 = 2*normForm u v ∧
    u^4+v^4+(u+v)^4 = 2*(normForm u v)^2 ∧
    u^6+v^6+(u+v)^6 = 2*(normForm u v)^3 + 3*u^2*v^2*(u+v)^2 := by
  unfold normForm
  constructor <;> (try constructor) <;> ring

/-- Off the isotropic cone the quadratic moment is already nonzero. -/
theorem generic_quadratic_moment {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {u v : ZMod p}
    (h : normForm u v ≠ 0) : u^2+v^2+(u+v)^2 ≠ 0 := by
  rw [(abelian_moments u v).1]
  exact mul_ne_zero (two_ne hp) h

/-- On a nonzero isotropic direction the first two even moments vanish and
the sixth is nonzero. This is a calculation in the residue field. -/
theorem isotropic_moments {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {u v : ZMod p}
    (hn : u ≠ 0 ∨ v ≠ 0) (h : normForm u v = 0) :
    u^2+v^2+(u+v)^2 = 0 ∧ u^4+v^4+(u+v)^4 = 0 ∧ u^6+v^6+(u+v)^6 ≠ 0 := by
  have hu : u ≠ 0 := by
    rintro rfl
    have hv : v=0 := by simpa [normForm] using h
    simp [hv] at hn
  have hv : v ≠ 0 := by
    rintro rfl
    exact hu (by simpa [normForm] using h)
  have huv : u+v ≠ 0 := by
    intro hz
    have hw : u^2 = 0 := by
      unfold normForm at h
      linear_combination h-v*hz
    exact hu (by simpa using hw)
  obtain ⟨h2,h4,h6⟩ := abelian_moments u v
  rw [h2,h4,h6,h]
  simpa using mul_ne_zero (mul_ne_zero (mul_ne_zero (three_ne hp) (pow_ne_zero 2 hu))
    (pow_ne_zero 2 hv)) (pow_ne_zero 2 huv)

def Isotropic {p : ℕ} (a : ZMod p) := a^2+a+1 = 0

instance {p : ℕ} (a : ZMod p) : Decidable (Isotropic a) := inferInstanceAs (Decidable (_ = _))

theorem isotropic_cube {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (a : ZMod p) :
    Isotropic a ↔ a^3=1 ∧ a≠1 := by
  constructor
  · intro h
    unfold Isotropic at h
    constructor
    · linear_combination (a-1)*h
    · rintro rfl
      exact three_ne hp (by linear_combination h)
  · rintro ⟨h₁,h₂⟩
    have h : (a-1)*(a^2+a+1)=0 := by linear_combination h₁
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h₂)

theorem isotropic_residue {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (∃ a : ZMod p, Isotropic a) ↔ p%3 = 1 := by
  have hcard : Fintype.card (ZMod p)ˣ = p-1 := by rw [Fintype.card_units, ZMod.card]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨hpow,hne⟩ := (isotropic_cube hp a).mp ha
    have hn : a ≠ 0 := by rintro rfl; simp at hpow
    let u := Units.mk0 a hn
    have hu : orderOf u = 3 := orderOf_eq_prime (by
      apply Units.ext; simpa [u] using hpow) (fun h => hne (congrArg Units.val h))
    have hd := orderOf_dvd_card (x := u)
    rw [hu,hcard] at hd
    omega
  · intro hmod
    have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [hcard]; omega
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hd
    obtain ⟨hh,hn⟩ := orderOf_eq_prime_iff.mp hu
    refine ⟨u,(isotropic_cube hp _).mpr ⟨?_,fun h => hn (Units.ext h)⟩⟩
    exact congrArg Units.val hh

theorem isotropic_count {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (Finset.univ.filter (fun a : ZMod p => Isotropic a)).card = if p%3=1 then 2 else 0 := by
  classical
  split_ifs with hr
  · obtain ⟨a,ha⟩ := (isotropic_residue hp).mpr hr
    change a^2+a+1=0 at ha
    have hpair (b : ZMod p) : Isotropic b ↔ b=a ∨ b= -1-a := by
      unfold Isotropic
      constructor
      · intro hb
        have h : (b-a)*(b+a+1)=0 := by linear_combination hb-ha
        rcases mul_eq_zero.mp h with h|h
        · exact Or.inl (sub_eq_zero.mp h)
        · right; linear_combination h
      · rintro (rfl|rfl) <;> linear_combination ha
    have hne : a ≠ -1-a := by
      intro h
      have hz : 2*a+1=0 := by linear_combination h
      exact three_ne hp (by linear_combination 4*ha-(2*a+1)*hz)
    have hset : Finset.univ.filter (fun a : ZMod p => Isotropic a) = {a,-1-a} := by
      ext b
      simp [hpair]
    rw [hset, Finset.card_pair hne]
  · have hset : Finset.univ.filter (fun a : ZMod p => Isotropic a) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a _ ha
      exact hr ((isotropic_residue hp).mp ⟨a,ha⟩)
    simp [hset]


/-- The abelian character eigenvalue as an integral polynomial, in the coordinate X=ζ−1.
The three positive exponents and their inverses are lifted by their least residues. -/
noncomputable def abelianPolynomial {p : ℕ} [NeZero p] (u v : ZMod p) : Polynomial ℤ :=
  let edge (a : ZMod p) := (Polynomial.X + 1 : Polynomial ℤ)^a.val +
    (Polynomial.X + 1 : Polynomial ℤ)^(-a).val
  edge u + edge v + edge (u+v) - 6

private def falling {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 1
  | n+1 => (x-n)*falling x n

private theorem falling_nat {R : Type*} [CommRing R] (x n : ℕ) :
    falling (x:R) n = (x.descFactorial n : R) := by
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    by_cases hn : n≤x
    · simp [falling, ih, Nat.descFactorial_succ, Nat.cast_sub hn]
    · simp [falling, ih, Nat.descFactorial_succ, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : x<n)]

private theorem scaled_coefficient {p : ℕ} [Fact p.Prime] (u v : ZMod p) (n : ℕ) (hn : n≠0) :
    (n.factorial : ZMod p) * ((abelianPolynomial u v).coeff n : ZMod p) =
    (falling u n + falling (-u) n) + (falling v n + falling (-v) n) +
    (falling (u+v) n + falling (-(u+v)) n) := by
  have h (a : ZMod p) :
      (n.factorial : ZMod p)*(a.val.choose n : ZMod p) = falling a n := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, ← falling_nat]
    simp
  have hc : (6 : Polynomial ℤ).coeff n = 0 := by
    change ((6:ℕ) : Polynomial ℤ).coeff n = 0
    rw [Polynomial.coeff_natCast_ite, if_neg hn]
    rfl
  simp [abelianPolynomial, Polynomial.coeff_X_add_one_pow, hc, mul_add, h]

private def powerSum {p : ℕ} (u v : ZMod p) (n : ℕ) := u^n+v^n+(u+v)^n

private theorem coefficient_identities {p : ℕ} [Fact p.Prime] (u v : ZMod p) :
    let c (n : ℕ) := ((n.factorial : ZMod p)*((abelianPolynomial u v).coeff n : ZMod p))
    let m := powerSum u v
    c 1 = 0 ∧ c 2 = 2*m 2 ∧ c 3 = -6*m 2 ∧
    c 4 = 2*m 4+22*m 2 ∧ c 5 = -20*m 4-100*m 2 ∧
    c 6 = 2*m 6+170*m 4+548*m 2 := by
  dsimp only
  simp only [scaled_coefficient u v _ (by decide : 1≠0), scaled_coefficient u v _ (by decide : 2≠0),
    scaled_coefficient u v _ (by decide : 3≠0), scaled_coefficient u v _ (by decide : 4≠0),
    scaled_coefficient u v _ (by decide : 5≠0), scaled_coefficient u v _ (by decide : 6≠0)]
  norm_num [falling,powerSum]
  repeat' constructor
  all_goals ring

/-- The exact first nonzero coefficient in the integral abelian Fourier symbol
after reducing its coefficients modulo p. This includes the boundary case p=7. -/
theorem abelian_leading_order {p : ℕ} [hp' : Fact p.Prime] (hp : 5≤p) (u v : ZMod p)
    (hn : u≠0 ∨ v≠0) :
    let d := if normForm u v = 0 then 6 else 2
    ((abelianPolynomial u v).coeff d : ZMod p) ≠ 0 ∧
    ∀ n < d, ((abelianPolynomial u v).coeff n : ZMod p) = 0 := by
  let c (j : ℕ) : ZMod p := ((abelianPolynomial u v).coeff j : ZMod p)
  have c0 : c 0 = 0 := by
    have h0 : (6 : Polynomial ℤ).coeff 0 = 6 := by
      change ((6 : ℕ) : Polynomial ℤ).coeff 0 = 6
      simp [Polynomial.coeff_natCast_ite]
    norm_num [c,abelianPolynomial,Polynomial.coeff_X_add_one_pow,h0]
  have cancel (j : ℕ) (hj : j < p) (hz : (j.factorial : ZMod p)* c j = 0) : c j = 0 := by
    refine (mul_eq_zero.mp hz).resolve_left ?_
    rw [ZMod.natCast_zmod_eq_zero_iff_dvd, hp'.out.dvd_factorial]
    omega
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := coefficient_identities u v
  dsimp only at h1 h2 h3 h4 h5 h6
  have c1 : c 1 = 0 := cancel 1 (by omega) h1
  by_cases hQ : normForm u v = 0
  · have hp7 : 6<p := by
      have h5 : p≠5 := by
        rintro rfl
        have h := (by decide : ∀ u v : ZMod 5, normForm u v=0 → u=0 ∧ v=0) u v hQ
        exact hn.elim (fun a => a h.1) (fun b => b h.2)
      have hodd := Nat.Prime.mod_two_eq_one_iff_ne_two.mpr (show p≠2 by omega)
      omega
    obtain ⟨m2,m4,m6⟩ := isotropic_moments hp hn hQ
    change powerSum u v 2 = 0 at m2
    change powerSum u v 4 = 0 at m4
    change powerSum u v 6 ≠ 0 at m6
    simp only [m2,m4,mul_zero,zero_add,add_zero,sub_zero] at h2 h3 h4 h5 h6
    simp only [if_pos hQ]
    constructor
    · intro h
      exact mul_ne_zero (two_ne hp) m6 (by rw [←h6,h,mul_zero])
    · intro n hd
      change c n = 0
      interval_cases n
      · exact c0
      · exact c1
      · exact cancel 2 (by omega) h2
      · exact cancel 3 (by omega) h3
      · exact cancel 4 (by omega) h4
      · exact cancel 5 (by omega) h5
  · simp only [if_neg hQ]
    constructor
    · intro h
      have m2 : powerSum u v 2 ≠ 0 := generic_quadratic_moment hp hQ
      exact mul_ne_zero (two_ne hp) m2 (by rw [←h2,h,mul_zero])
    · intro n hd
      rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
      · exact c0
      · exact c1

/-- An integral specialization criterion. In a ramified integer ring, the relation
π^(p−1) ∣ p and reduction on integer constants suffice to transfer the exact leading
residue coefficient to an exact π-divisibility statement. The hypothesis P(0)=0
retains the boundary case d=p−1. -/
theorem specialize_leading_order {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]
    (π : R) (hπ : π≠0) (hram : π^(p-1) ∣ (p:R))
    (hres : ∀ a : ℤ, π ∣ (a:R) → (p:ℤ) ∣ a) (P : Polynomial ℤ)
    (h0 : P.coeff 0=0) (d : ℕ) (hd : d≤p-1)
    (hunit : (P.coeff d : ZMod p) ≠ 0) (hlo : ∀ j<d, (P.coeff j : ZMod p)=0) :
    π^d ∣ P.eval₂ (Int.castRingHom R) π ∧ ¬ π^(d+1) ∣ P.eval₂ (Int.castRingHom R) π := by
  let term (i : ℕ) := (P.coeff i : R)*π^i
  have hdMem : d ∈ P.support := by
    apply Polynomial.mem_support_iff.mpr
    intro h
    exact hunit (by simp [h])
  have hs : P.eval₂ (Int.castRingHom R) π = (∑ i ∈ P.support.erase d, term i)+term d := by
    rw [Finset.sum_erase_add _ _ hdMem, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    rfl
  have high : π^(d+1) ∣ ∑ i ∈ P.support.erase d, term i := by
    apply Finset.dvd_sum
    intro i hi
    have hne := (Finset.mem_erase.mp hi).1
    by_cases hlt : i<d
    · have hi0 : 0 < i := by
        by_contra! hh
        obtain rfl : i=0 := by omega
        exact (Polynomial.mem_support_iff.mp (Finset.mem_erase.mp hi).2) h0
      have hint := (ZMod.intCast_zmod_eq_zero_iff_dvd (P.coeff i) p).mp (hlo i hlt)
      obtain ⟨b,hb⟩ := hint
      have hcoeff : π^d ∣ (P.coeff i : R) := by
        rw [hb, Int.cast_mul, Int.cast_natCast]
        exact dvd_mul_of_dvd_left ((pow_dvd_pow π hd).trans hram) _
      have hz : π ∣ π^i := dvd_pow_self π hi0.ne'
      simpa [pow_succ,term] using mul_dvd_mul hcoeff hz
    · exact dvd_mul_of_dvd_right (pow_dvd_pow π (by omega : d + 1 ≤ i)) _
  rw [hs]
  constructor
  · exact dvd_add ((pow_dvd_pow π (by omega : d ≤ d + 1)).trans high) (dvd_mul_left _ _)
  · intro hall
    have ht : π^(d+1) ∣ term d := (dvd_add_right high).mp hall
    obtain ⟨z,hz⟩ := ht
    have hz' : (P.coeff d : R) = π*z := by
      apply mul_left_cancel₀ (pow_ne_zero d hπ)
      simpa [term, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hz
    exact hunit ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hres _ ⟨z,hz'⟩))

theorem abelian_specialization {p : ℕ} [hp' : Fact p.Prime] (hp : 5≤p)
    {R : Type*} [CommRing R] [IsDomain R] (π : R) (hπ : π≠0)
    (hram : π^(p-1) ∣ (p:R)) (hres : ∀ a : ℤ, π ∣ (a:R) → (p:ℤ) ∣ a)
    (u v : ZMod p) (hn : u≠0 ∨ v≠0) :
    let d := if normForm u v=0 then 6 else 2
    let f := (abelianPolynomial u v).eval₂ (Int.castRingHom R) π
    π^d ∣ f ∧ ¬π^(d+1) ∣ f := by
  have hc := abelian_leading_order hp u v hn
  apply specialize_leading_order π hπ hram hres _ _ _ _ hc.1 hc.2
  · norm_num [abelianPolynomial, Polynomial.coeff_X_add_one_pow]
  · split_ifs with h
    · have h5 : p≠5 := by
        rintro rfl
        have hz := (by decide : ∀ a b : ZMod 5, normForm a b=0 → a=0 ∧ b=0) u v h
        exact hn.elim (fun a => a hz.1) (fun b => b hz.2)
      have hodd := Nat.Prime.mod_two_eq_one_iff_ne_two.mpr (show p≠2 by omega)
      omega
    · omega

/-- Ramification of p at a nontrivial pth root in any integral domain.
Only the binomial theorem and primality of p enter the proof. -/
theorem root_ramification {p : ℕ} [hp' : Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]
    (ζ : R) (hz : ζ^p=1) (hne : ζ≠1) : (ζ-1)^(p-1) ∣ (p:R) := by
  let π := ζ-1
  have hgeom : (∑ i ∈ Finset.range p, ζ^i) = 0 := by
    have hg := geom_sum_mul ζ p
    rw [hz,sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne)
  have hp0 := hp'.out.pos
  have hsum : (∑ i ∈ Finset.range p, (p.choose (i+1):R)*π^i) = 0 := by
    have hg := congrArg (Polynomial.eval π) (Polynomial.geom_sum_X_comp_X_add_one_eq_sum (R:=R) p)
    simpa [Polynomial.eval_comp,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_add,π,hgeom] using hg.symm
  have eqRange : Finset.range p = Finset.range ((p-1)+1) := by congr 1; omega
  rw [eqRange,Finset.sum_range_succ'] at hsum
  simp only [zero_add,Nat.choose_one_right,pow_zero,mul_one] at hsum
  have main (k : ℕ) (hk : k ≤ p-1) : π^k ∣ (p:R) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have high : π^(k+1) ∣ ∑ i ∈ Finset.range (p-1), (p.choose (i+1+1):R)*π^(i+1) := by
        apply Finset.dvd_sum
        intro i hi
        have hilt := Finset.mem_range.mp hi
        by_cases hlast : i+1+1=p
        · exact dvd_mul_of_dvd_right (pow_dvd_pow π (by omega : k + 1 ≤ i+1)) _
        · have hd := hp'.out.dvd_choose_self (k:=i+1+1) (by omega) (by omega)
          obtain ⟨m,hm⟩ := hd
          have hc : π^k ∣ (p.choose (i+1+1):R) := by
            rw [hm,Nat.cast_mul]; exact dvd_mul_of_dvd_left prev _
          simpa [pow_succ] using mul_dvd_mul hc (dvd_pow_self π (by omega : i+1≠0))
      exact (dvd_add_right high).mp (hsum ▸ dvd_zero _)
  exact main _ le_rfl

/-- The actual abelian eigenvalue has exact exponent 2 or 6 at ζ−1 in any integral
domain where ζ is a nontrivial pth root of unity and ζ−1 is a nonunit. -/
theorem abelian_root_order {p : ℕ} [hprime : Fact p.Prime] (hp : 5≤p)
    {R : Type*} [CommRing R] [IsDomain R] (ζ : R) (hz : ζ^p=1) (hne : ζ≠1)
    (hnunit : ¬ IsUnit (ζ-1)) (u v : ZMod p) (hn : u≠0 ∨ v≠0) :
    let d := if normForm u v=0 then 6 else 2
    let g (a : ZMod p) := ζ^a.val + ζ^(-a).val
    let f := g u + g v + g (u+v) - 6
    (ζ-1)^d ∣ f ∧ ¬(ζ-1)^(d+1) ∣ f := by
  have hram := root_ramification ζ hz hne
  have hres (a : ℤ) (ha : ζ-1 ∣ (a:R)) : (p:ℤ) ∣ a := by
    by_contra h
    have hc : IsCoprime (p:ℤ) a := Int.isCoprime_iff_nat_coprime.mpr (by
      simpa using hprime.out.coprime_iff_not_dvd.mpr (fun hh => h (Int.natCast_dvd.mpr hh)))
    have hcR : IsCoprime (p:R) (a:R) := by simpa using hc.map (Int.castRingHom R)
    exact hnunit (hcR.isUnit_of_dvd' ((dvd_pow_self _ (by omega : p-1≠0)).trans hram) ha)
  simpa [abelianPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow]
    using abelian_specialization hp (ζ-1) (sub_ne_zero.mpr hne) hram hres u v hn

end Heisenberg
