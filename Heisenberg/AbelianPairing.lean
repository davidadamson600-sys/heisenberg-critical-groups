import Heisenberg.Abelian
import Heisenberg.CyclotomicTrace
import Heisenberg.AbelianValuation
import Heisenberg.Arithmetic
import Heisenberg.Ladder
import Heisenberg.Lattice
import Mathlib.Data.Nat.Choose.Basic

namespace Heisenberg.AbelianPairing

variable {p : ℕ} [Fact p.Prime]

abbrev Plane (p : ℕ) := ZMod p × ZMod p

def Q (z : Plane p) := z.1^2+z.1*z.2+z.2^2

private def reflect : Plane p ≃ Plane p where
  toFun z := (z.1,-z.1-z.2)
  invFun z := (z.1,-z.1-z.2)
  left_inv z := by rcases z with ⟨u,v⟩; simp
  right_inv z := by rcases z with ⟨u,v⟩; simp

private theorem reflect_Q (z : Plane p) : Q (reflect z)=Q z := by
  simp [Q,reflect]
  ring

/-- Entries of the ordinary Fourier moment matrix, summed over all vectors.
Each projective direction occurs p−1 times and the zero-vector term vanishes. -/
def ordinaryA (p : ℕ) [Fact p.Prime] := ∑ z : Plane p, z.1^2/Q z
def ordinaryB (p : ℕ) [Fact p.Prime] := ∑ z : Plane p, z.1*z.2/Q z
def ordinaryC (p : ℕ) [Fact p.Prime] := ∑ z : Plane p, z.2^2/Q z

theorem ordinary_entries (h : ∀ z : Plane p, Q z=0 → z=0) :
    ordinaryA p = ordinaryC p ∧ ordinaryA p = -2*ordinaryB p ∧ 3*ordinaryB p=1 := by
  have hAC : ordinaryA p = ordinaryC p := by
    unfold ordinaryA ordinaryC
    rw [←Equiv.sum_comp (Equiv.prodComm (ZMod p) (ZMod p)) (fun z : Plane p => z.1^2/Q z)]
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    simp [Q]
    ring
  have hBB := Equiv.sum_comp (reflect (p:=p)) (fun z : Plane p => z.1*z.2/Q z)
  have hT : ordinaryB p = -ordinaryA p-ordinaryB p := by
    unfold ordinaryA ordinaryB
    conv_lhs => rw [←hBB]
    rw [←Finset.sum_neg_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [reflect_Q]
    change z.1*(-z.1-z.2)/Q z = _
    ring
  have hS : ordinaryA p + ordinaryB p + ordinaryC p = -1 := by
    unfold ordinaryA ordinaryB ordinaryC
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    have eq (z : Plane p) : z.1^2/Q z + z.1*z.2/Q z + z.2^2/Q z =
        if z=0 then 0 else 1 := by
      rw [←add_div,←add_div]
      change Q z /Q z = _
      by_cases hz : z=0
      · subst z; simp [Q]
      · simp [hz,div_self (fun hh => hz (h z hh))]
    simp_rw [eq]
    have hs : (∑ z : Plane p, (1:ZMod p)) = 0 := by simp [Plane]
    have h1 : (∑ z : Plane p, if z=0 then (1:ZMod p) else 0) = 1 := by simp
    have split (z : Plane p) : (if z=0 then (0:ZMod p) else 1) = 1 - (if z=0 then 1 else 0) := by
      by_cases hz : z=0 <;> simp [hz]
    simp_rw [split,Finset.sum_sub_distrib,hs,h1,zero_sub]
  exact ⟨hAC,by linear_combination hT, by linear_combination -hS-hAC+2*hT⟩

theorem ordinary_perfect (hp : 5 ≤ p) (h : ∀ z : Plane p, Q z=0 → z=0) :
    ∀ x y : ZMod p, ordinaryA p*x + ordinaryB p*y=0 →
      ordinaryB p*x + ordinaryC p*y=0 → x=0 ∧ y=0 := by
  obtain ⟨hac,ha,hb⟩ := ordinary_entries h
  intro x y hx hy
  rw [←hac,ha] at hy
  rw [ha] at hx
  have hu : ordinaryB p ≠ 0 := by intro hz; rw [hz,mul_zero] at hb; exact zero_ne_one hb
  have h₁ : ordinaryB p*(-2*x+y) = 0 := by linear_combination hx
  have h₂ : ordinaryB p*(x-2*y) = 0 := by linear_combination hy
  have e₁ := (mul_eq_zero.mp h₁).resolve_left hu
  have e₂ := (mul_eq_zero.mp h₂).resolve_left hu
  constructor
  · apply (mul_eq_zero.mp (show 3*x=0 by linear_combination -2*e₁-e₂)).resolve_left (three_ne hp)
  · apply (mul_eq_zero.mp (show 3*y=0 by linear_combination -e₁-2*e₂)).resolve_left (three_ne hp)

abbrev Index (d : ℕ) := Bool × Fin d

/-- A moment of positive binomial degree on one of two coordinate axes. -/
def binom {d : ℕ} (z : Plane p) (j : Index d) : ZMod p :=
  ((if j.1 then z.2 else z.1).val.choose (j.2.val+1) : ℕ)

private def sample {p d : ℕ} (i : Index d) : Plane p :=
  if i.1 then (0,(i.2.val+1:ℕ)) else ((i.2.val+1:ℕ),0)

private def chip (v : Plane p) : Lattice.DivZero (Plane p) :=
  ⟨(Pi.single v (1:ℤ)) - Pi.single (0:Plane p) (1:ℤ), by
    change (∑ i : Plane p, ((Pi.single v (1:ℤ) : Plane p → ℤ) i - (Pi.single (0:Plane p) (1:ℤ) : Plane p → ℤ) i)) = 0
    simp [Finset.sum_sub_distrib]⟩

def moment {d : ℕ} (e : Plane p ≃ Plane p) (c : Lattice.DivZero (Plane p)) (j : Index d) : ZMod p :=
  ∑ v : Plane p, (c.val v : ZMod p)*binom (e v) j

private theorem chip_moment {d : ℕ} (e : Plane p ≃ Plane p) (h₀ : e 0=0) (z : Plane p) (j : Index d) :
    moment e (chip z) j=binom (e z) j := by
  classical
  simp only [moment,chip,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,Pi.single_apply]
  simp [apply_ite,ite_mul,h₀,binom]

private def binomMatrix {d : ℕ} : Matrix (Index d) (Index d) (ZMod p) :=
  fun i j => if i.1=j.1 then ((i.2.val+1).choose (j.2.val+1) : ℕ) else 0

theorem binom_at_sample {d : ℕ} (h : d<p) (i j : Index d) :
    binom (sample (p:=p) i) j=binomMatrix i j := by
  obtain ⟨b,i⟩ := i
  obtain ⟨c,j⟩ := j
  have hi : i.val+1 < p := by omega
  have hv : ((i.val:ZMod p)+1).val=i.val+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using (show (((i.val+1:ℕ):ZMod p)).val = i.val+1 by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi])
  cases b <;> cases c <;> simp [binom,sample,binomMatrix,hv]

theorem binom_independent {d : ℕ} :
    Function.Injective (binomMatrix (p:=p) (d:=d)).mulVecLin := by
  apply weighted_minor_injective (fun i : Index d => i.2.val)
  · intro i j hij hne
    unfold binomMatrix
    split_ifs with he
    · have hh : i.2.val < j.2.val := by
        by_contra! hn
        exact hne (Prod.ext he (Fin.ext (Nat.le_antisymm hij hn)))
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · rfl
  · intro i; simp [binomMatrix]

/-- Independence of the two families of moment characters on the integral divisor
lattice. The argument uses only the displayed basis divisors, including at p=7. -/
theorem divisor_moments_independent {d : ℕ} (hd : d<p)
    (e : Plane p ≃ Plane p) (h₀ : e 0=0) (b : Index d → ZMod p)
    (hb : ∀ c : Lattice.DivZero (Plane p), ∑ j, moment e c j * b j = 0) : b=0 := by
  apply binom_independent
  rw [map_zero]
  funext i
  have hh := hb (chip (e.symm (sample i)))
  simp_rw [chip_moment e h₀,Equiv.apply_symm_apply,binom_at_sample hd] at hh
  exact hh

private def momentMap {d : ℕ} (e : Plane p ≃ Plane p) :
    Lattice.DivZero (Plane p) →ₗ[ℤ] (Index d → ZMod p) where
  toFun := moment e
  map_add' c v := by ext j; simp [moment,add_mul,Finset.sum_add_distrib]
  map_smul' n c := by ext j; simp [moment,zsmul_eq_mul,Finset.mul_sum,mul_assoc]

/-- The 2d moments have independent integral lifts: every residue vector is
attained by an integral divisor of degree zero. -/
theorem divisor_moments_surjective {d : ℕ} (hd : d<p)
    (e : Plane p ≃ Plane p) (h₀ : e 0=0) :
    Function.Surjective (moment (d:=d) e) := by
  classical
  let A := binomMatrix (p:=p) (d:=d)
  have ha : Function.Injective A.transpose.mulVecLin := by
    apply weighted_minor_injective (fun i : Index d => d-i.2.val)
    · intro i j hij hne
      change (if j.1=i.1 then (((j.2.val+1).choose (i.2.val+1):ℕ):ZMod p) else 0) = 0
      split_ifs with he
      · have hlt : j.2.val < i.2.val := by
          by_contra! hn
          have hi := i.2.isLt
          have hj := j.2.isLt
          exact hne (Prod.ext he.symm (Fin.ext (by omega)))
        rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
      · rfl
    · intro i
      change binomMatrix i i ≠ (0:ZMod p)
      simp [binomMatrix]
  intro b
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp ha b
  let v (i : Index d) := e.symm (sample (p:=p) i)
  let c := ∑ i, (w i).val • chip (v i)
  refine ⟨c,?_⟩
  change momentMap (d:=d) e (∑ i, (w i).val • chip (v i)) = b
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply,map_nsmul,Pi.smul_apply]
  change (∑ i, (w i).val • moment e (chip (v i)) j)=b j
  simp_rw [chip_moment e h₀]
  simp only [v,Equiv.apply_symm_apply,binom_at_sample hd,nsmul_eq_mul,ZMod.natCast_zmod_val]
  have hh := congrFun hw j
  change (∑ i, binomMatrix i j * w i) = b j at hh
  simpa only [mul_comm] using hh

/-- The radical of a nonsingular pairing pulled back through these moments is
exactly the simultaneous vanishing locus of all the integral moments. -/
theorem moment_radical {d : ℕ} (hd : d<p) (e : Plane p ≃ Plane p) (h₀ : e 0=0)
    (T : Matrix (Index d) (Index d) (ZMod p)) (hn : Function.Injective T.mulVecLin)
    (u : Lattice.DivZero (Plane p)) :
    (∀ v : Lattice.DivZero (Plane p), (∑ j, moment e v j*T.mulVec (moment e u) j)=0)
      ↔ moment (d:=d) e u = 0 := by
  classical
  constructor
  · intro h
    apply hn
    rw [map_zero]
    funext j
    obtain ⟨v,hv⟩ := divisor_moments_surjective hd e h₀ (Pi.single j 1)
    have hz := h v
    rw [hv] at hz
    simpa [Pi.single_apply, ite_mul] using hz
  · intro he v
    simp [he]

/-- Anti-diagonal invertibility for two split directions; arbitrary terms below
that anti-diagonal include the ordinary degree-one moment contribution. -/
theorem split_nondegenerate {k : Type*} [Field k] {d : ℕ} (T : Matrix (Index d) (Index d) k)
    (hz : ∀ i j, d-1 < i.2.val+j.2.val → T i j=0)
    (hx : ∀ i j, i.2.val+j.2.val=d-1 → i.1≠j.1 → T i j=0)
    (hn : ∀ i j, i.2.val+j.2.val=d-1 → i.1=j.1 → T i j≠0) :
    Function.Injective T.mulVecLin := by
  let rev (i : Index d) : Index d := (i.1,i.2.rev)
  let A : Matrix (Index d) (Index d) k := fun i j => T (rev i) j
  have hrev (i : Index d) : (rev i).2.val + i.2.val = d-1 := by
    change (Fin.rev i.2).val + i.2.val = d-1
    simp [Fin.rev]; omega
  have ha : Function.Injective A.mulVecLin := by
    apply weighted_minor_injective (fun i : Index d => i.2.val)
    · intro i j hij hne
      have hr := hrev i
      by_cases hd : i.2.val=j.2.val
      · apply hx _ j (by omega)
        intro he
        exact hne (Prod.ext he (Fin.ext hd))
      · apply hz _ j (by omega)
    · intro i; exact hn _ _ (hrev i) rfl
  intro u v huv
  apply ha
  funext i
  exact congrFun huv (rev i)

section Numerators
open Polynomial

/-- Fourier numerator of an actual integral degree-zero divisor, in the
uniformizer variable X = ζ−1. -/
noncomputable def numerator (c : Lattice.DivZero (Plane p)) (a : Plane p → ZMod p) : ℤ[X] :=
  ∑ v, C (c.val v) * (X+1)^(a v).val

theorem numerator_coeff (c : Lattice.DivZero (Plane p)) (a : Plane p → ZMod p) (i : ℕ) :
    (numerator c a).coeff i = ∑ v, c.val v * ((a v).val.choose i : ℕ) := by
  simp [numerator,finset_sum_coeff,coeff_X_add_one_pow]

theorem numerator_constant (c : Lattice.DivZero (Plane p)) (a : Plane p → ZMod p) :
    (numerator c a).coeff 0 = 0 := by
  rw [numerator_coeff]
  have h : ∑ v, c.val v = 0 := c.property
  simpa using h

theorem numerator_eval {K : Type*} [Field K] (c : Lattice.DivZero (Plane p)) (a : Plane p → ZMod p)
    (ζ : K) : (numerator c a).eval₂ (Int.castRingHom K) (ζ-1) = ∑ v, (c.val v:K)*ζ^(a v).val := by
  classical
  unfold numerator
  rw [eval₂_finset_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, sub_add_cancel]
  rfl

theorem numerator_moment {d : ℕ} (c : Lattice.DivZero (Plane p)) (e : Plane p ≃ Plane p)
    (j : Index d) : (((numerator c (fun v => if j.1 then (e v).2 else (e v).1)).coeff
      (j.2.val+1) : ℤ):ZMod p) = moment e c j := by
  rw [numerator_coeff]
  simp [moment,binom]

end Numerators

section Trace
open CyclotomicTrace Polynomial
variable {K R : Type*} [Field K] [CharZero K] [CommRing R]

omit [CharZero K] in
private theorem orbit_congr {f g : ZMod p → K} (h : ∀ u ≠ 0, f u = g u) :
    orbitSum f=orbitSum g := by
  apply Finset.sum_congr rfl
  intro u hu
  exact h u (Finset.mem_erase.mp hu).1

private theorem uniformizer_ne (ψ : AddChar (ZMod p) K) (hψ : ψ ≠ 0) {u : ZMod p}
    (hu : u ≠ 0) : ψ u - 1 ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have h (v : ZMod p) : ψ (u*v) = 1 := by
    simpa [nsmul_eq_mul,mul_comm,he] using ψ.map_nsmul_eq_pow v.val u
  have hc := Fourier.orthogonality ψ hψ u
  simp [hu,h] at hc
  exact (Fact.out : p.Prime).ne_zero hc

/-- Orbit coefficient of the inverse character eigenvalue with total binomial degree j. -/
noncomputable def orbitEntry (ψ : AddChar (ZMod p) K) (D : ZMod p → K) (j : ℕ) :=
  orbitSum (fun u => (ψ u-1)^j / D u)

/-- Given a polynomial representative of the unit inverse π^s/D on its Galois
orbit, the anti-diagonal coefficient reduces to −U(1), and all higher
coefficients vanish in the residue field. Lower positive degrees remain integral. -/
theorem orbit_entry_shape (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) (ι : R →+* K)
    (s : ℕ) (hs : s ≤ p-1) (U : R[X]) (D : ZMod p → K)
    (hU : ∀ u ≠ 0, (ψ u-1)^s / D u = U.eval₂ ι (ψ u)) :
    (∀ j : ℕ, 0<j → ∃ b : R, orbitEntry ψ D j=ι b) ∧
    (∃ b : R, orbitEntry ψ D s=ι (((p:R)-1)*U.eval 1+(p:R)*b)) ∧
    (∀ j : ℕ, s<j → ∃ b : R, orbitEntry ψ D j=ι ((p:R)*b)) := by
  have hmid : orbitEntry ψ D s = orbitSum (fun u => U.eval₂ ι (ψ u)) := orbit_congr hU
  have hup (j : ℕ) (hj : s ≤ j) : orbitEntry ψ D j =
      orbitSum (fun u => (((X-1)^(j-s)*U : R[X]).eval₂ ι (ψ u))) := by
    apply orbit_congr
    intro u hu
    simp only [eval₂_mul,eval₂_pow,eval₂_sub,eval₂_X,eval₂_one]
    rw [←hU u hu,←mul_div_assoc,←pow_add, Nat.sub_add_cancel hj]
  constructor
  · intro j hj
    by_cases hsj : s≤j
    · rw [hup j hsj]
      rw [trace_polynomial ψ hψ]
      exact ⟨_,rfl⟩
    · have hlow : orbitEntry ψ D j = orbitSum (fun u => U.eval₂ ι (ψ u)/(ψ u-1)^(s-j)) := by
        apply orbit_congr
        intro u hu
        rw [←hU u hu]
        have ht : s=j+(s-j) := by omega
        conv_rhs => lhs; lhs; rw [ht,pow_add]
        have hz := pow_ne_zero (s-j) (uniformizer_ne ψ hψ hu)
        rw [div_right_comm, mul_div_cancel_right₀ _ hz]
      rw [hlow]
      exact trace_inverse_uniformizer ψ hψ ι U (s-j) (by omega)
  constructor
  · rw [hmid]
    exact trace_residue ψ hψ ι U
  · intro j hj
    rw [hup j hj.le]
    obtain ⟨b,hb⟩ := trace_residue ψ hψ ι ((X-1)^(j-s)*U)
    exact ⟨b,by simpa [Nat.sub_ne_zero_of_lt hj] using hb⟩

end Trace


section Normalized
open Polynomial AbelianValuation CyclotomicTrace

omit [Fact p.Prime] in
/-- The kernel of reduction in the integral cyclotomic order is generated by ζ−1.
The argument lifts a polynomial with p-divisible value at 1 and subtracts a
multiple of the cyclotomic relation. -/
theorem uniformizer_dvd_of_residue (V : ℤ[X]) (h : (p:ℤ) ∣ V.eval 1) :
    root p - 1 ∣ Ideal.Quotient.mk (geomIdeal p) V := by
  obtain ⟨n,hn⟩ := h
  have hd : X-C (1:ℤ) ∣ V-C n*geom p := dvd_iff_isRoot.mpr (by
    simp [IsRoot,hn,geom,eval_finset_sum,mul_comm])
  obtain ⟨f,hf⟩ := hd
  let mk := Ideal.Quotient.mk (geomIdeal p)
  have hq : mk (geom p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton_self _)
  refine ⟨mk f,?_⟩
  simpa [map_sub,map_mul,hq,mk,root] using congrArg mk hf

/-- Integral unit numerator of a signed abelian eigenvalue, with its
nonvanishing residue at 1. -/
theorem integral_unit_factor (hp : 5 ≤ p) (a b : ZMod p) (hab : ¬(a=0 ∧ b=0)) :
    let s := if AbelianValuation.Q a b=0 then 6 else 2
    ∃ V : ℤ[X], ((V.eval 1 : ℤ) : ZMod p) ≠ 0 ∧
      eigenvalue (root p) a b = (root p-1)^s * Ideal.Quotient.mk (geomIdeal p) V := by
  obtain ⟨⟨v,hv⟩,hn⟩ := eigenvalue_order hp a b hab
  obtain ⟨V,rfl⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨V,?_,hv⟩
  intro hz
  obtain ⟨c,hc⟩ := uniformizer_dvd_of_residue V ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  exact hn ⟨c, by rw [hv,hc,pow_succ,mul_assoc]⟩

variable {K : Type*} [Field K] [CharZero K]

/-- Evaluation map on the integral cyclotomic order for each nontrivial character. -/
noncomputable def orbitEval (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) (u : ZMod p) (hu : u≠0) :
    Order p →+* K :=
  Ideal.Quotient.lift _ (eval₂RingHom (Int.castRingHom K) (ψ u)) (by
    intro f hf
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul]
    suffices (eval₂RingHom (Int.castRingHom K) (ψ u)) (geom p) = 0 by rw [this,zero_mul]
    have onep : ψ u ^ p = 1 := by rw [← ψ.map_nsmul_eq_pow,nsmul_eq_mul]; simp
    have gsum := geom_sum_mul (ψ u) p
    rw [onep,sub_self] at gsum
    simpa [geom,eval₂_finset_sum] using (mul_eq_zero.mp gsum).resolve_right (uniformizer_ne ψ hψ hu))

/-- The normalized ordinary eigenvalue itself reduces to 2Q in the integral
cyclotomic order. This fixes the relative weights between ordinary directions. -/
theorem ordinary_normalized_residue (hp : 5≤p) (a b : ZMod p) (V : ℤ[X])
    (hV : eigenvalue (root p) a b = (root p-1)^2 * Ideal.Quotient.mk (geomIdeal p) V) :
    ((V.eval 1 : ℤ) : ZMod p) = 2*AbelianValuation.Q a b := by
  let π := root p-1
  let f := AbelianValuation.poly a b
  let E := eval₂RingHom (Int.castRingHom (Order p)) π
  let ρ := residue p
  have h0 : f.coeff 0=0 := AbelianValuation.constant_zero a b
  obtain ⟨h1,h2,_⟩ := AbelianValuation.coefficients a b
  have h1' : (f.coeff 1 : ZMod p)=0 := by simpa [f] using h1
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1'
  obtain ⟨w,hw⟩ := CyclotomicTrace.ramification_witness p (Int.castRingHom (Order p))
  let w' := w.eval₂ (Int.castRingHom (Order p)) (root p)
  have hpr : (p:Order p)=π^(p-1)*w' := by rw [hw (root p) (root_relation p),mul_comm]
  have hr : ρ π=0 := by simp [ρ,π,residue_root]
  have hfa (g : ℤ[X]) : E (divX g)*π+(g.coeff 0:Order p)=E g := by
    simpa only [map_add,map_mul,show E X=π from by simp [E],
      show ∀ x:ℤ, E (C x)=(x:Order p) from fun x => by simp [E]] using congrArg E (divX_mul_X_add g)
  have hp2 : π^(p-1) = π*π^(p-2) := by rw [←pow_succ']; congr 1; omega
  let v := E (divX (divX f)) + π^(p-2)*w'*(q:Order p)
  have hA : E f = π^2*v := by
    rw [←hfa f,←hfa (divX f),h0,coeff_divX,zero_add,hq,Int.cast_mul,Int.cast_natCast,hpr,hp2]
    simp [v]
    ring
  have hF : E f = π^2 * Ideal.Quotient.mk (geomIdeal p) V := by
    exact (AbelianValuation.evaluate a b (root p)).trans hV
  have hv := ((uniformizer_regular p).pow 2) (hA.symm.trans hF)
  have hcoef := congrArg ρ (hfa (divX (divX f)))
  simp only [map_add,map_mul,hr,mul_zero,zero_add,coeff_divX,map_intCast] at hcoef
  have hvr : ρ v = (f.coeff 2 : ZMod p) := by
    simpa [v,hr,Nat.sub_ne_zero_of_lt (show 2<p by omega)] using hcoef.symm
  have hmk : ρ (Ideal.Quotient.mk (geomIdeal p) V) = ((V.eval 1 : ℤ) : ZMod p) := by
    simp [ρ,residue,eval₂_at_one]
  rw [←hmk,←hv,hvr]
  have h₂ : (2:ZMod p)*(f.coeff 2 : ZMod p)=4*AbelianValuation.Q a b := by simpa [f] using h2
  apply mul_left_cancel₀ (two_ne hp)
  linear_combination h₂

theorem eigenvalue_orbit_factor (hp : 5≤p) (a b : ZMod p) (hab : ¬(a=0 ∧ b=0))
    (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) :
    let s := if AbelianValuation.Q a b=0 then 6 else 2
    ∃ V : ℤ[X], ((V.eval 1 : ℤ) : ZMod p) ≠ 0 ∧
      (AbelianValuation.Q a b ≠ 0 → ((V.eval 1 : ℤ):ZMod p)=2*AbelianValuation.Q a b) ∧
      ∀ u ≠ 0, eigenvalue (ψ u) a b =
      (ψ u-1)^s * V.eval₂ (Int.castRingHom K) (ψ u) := by
  obtain ⟨V,hn,hV⟩ := integral_unit_factor hp a b hab
  refine ⟨V,hn,?_,?_⟩
  · intro hq
    exact ordinary_normalized_residue hp a b V (by simpa [hq] using hV)
  intro u hu
  let E := orbitEval ψ hψ u hu
  have he : E (root p) = ψ u := by simp [E,root,orbitEval]
  have hmk : E (Ideal.Quotient.mk (geomIdeal p) V) = V.eval₂ (Int.castRingHom K) (ψ u) := rfl
  simpa only [eigenvalue,map_sub,map_sum,map_pow,map_ofNat,map_mul,map_one,he,hmk] using congrArg E hV

/-- Product over the Galois conjugates with the identity factor omitted. -/
noncomputable def cofactorPoly (V : ℤ[X]) := ∏ a ∈ (Finset.univ : Finset (ZMod p)ˣ).erase 1,
  V.comp (X^((a : ZMod p).val))

noncomputable def normPoly (V : ℤ[X]) := ∏ a : (ZMod p)ˣ, V.comp (X^((a : ZMod p).val))

theorem norm_factor (V : ℤ[X]) : normPoly (p:=p) V = cofactorPoly (p:=p) V * V := by
  have h := Finset.prod_erase_mul (s := (Finset.univ : Finset (ZMod p)ˣ))
    (fun a : (ZMod p)ˣ => V.comp (X^((a : ZMod p).val))) (Finset.mem_univ 1)
  simpa [normPoly,cofactorPoly,ZMod.val_one'' (Fact.out : p.Prime).ne_one] using h.symm

theorem norm_residue (V : ℤ[X]) : (normPoly (p:=p) V).eval 1 =
    (V.eval 1)^Fintype.card (ZMod p)ˣ := by
  simp [normPoly,eval_prod,eval_comp]

omit [CharZero K] in
theorem norm_orbit_constant (ψ : AddChar (ZMod p) K) (V : ℤ[X]) (u : ZMod p) (hu : u≠0) :
    (normPoly (p:=p) V).eval₂ (Int.castRingHom K) (ψ u) =
      ∏ a : (ZMod p)ˣ, V.eval₂ (Int.castRingHom K) (ψ (a : ZMod p)) := by
  have h (a : (ZMod p)ˣ) : ψ u ^ ((a : ZMod p).val) = ψ ((a : ZMod p)*u) := by
    rw [←ψ.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]
  simp only [normPoly,eval₂_finset_prod,eval₂_comp,eval₂_pow,eval₂_X,h]
  simpa using Equiv.prod_comp (Equiv.mulRight (Units.mk0 u hu))
    (fun a : (ZMod p)ˣ => V.eval₂ (Int.castRingHom K) (ψ (a : ZMod p)))

/-- A single integer prime to p clears the normalized inverse in every embedding.
Its construction uses the conjugate-product polynomial and the integral trace. -/
theorem inverse_polynomial (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) (V : ℤ[X])
    (hV : ((V.eval 1 : ℤ) : ZMod p)≠0) :
    ∃ (b : ℤ) (U : ℤ[X]), (b : ZMod p) ≠ 0 ∧ ((U.eval 1 : ℤ) : ZMod p) ≠ 0 ∧
      (b : ZMod p) = ((V.eval 1 : ℤ):ZMod p)*((U.eval 1 : ℤ):ZMod p) ∧
      ∀ u ≠ 0, (b:K) = V.eval₂ (Int.castRingHom K) (ψ u) * U.eval₂ (Int.castRingHom K) (ψ u) := by
  let N := normPoly (p:=p) V
  let C₀ := cofactorPoly (p:=p) V
  obtain ⟨c,hc⟩ := trace_residue ψ hψ (Int.castRingHom K) N
  let b : ℤ := ((p:ℤ)-1)*N.eval 1 + p*c
  have hb : (b : ZMod p)≠0 := by
    simp [b,N,norm_residue,hV]
  let U : ℤ[X] := C ((p:ℤ)-1) * C₀
  have hC : ((C₀.eval 1 : ℤ) : ZMod p)≠0 := by
    have hn : ((N.eval 1 : ℤ) : ZMod p) ≠ 0 := by simp [N,norm_residue,hV]
    rw [show N=C₀*V from norm_factor V,eval_mul,Int.cast_mul] at hn
    exact left_ne_zero_of_mul hn
  refine ⟨b,U,hb,by simpa [U] using hC,?_,?_⟩
  · simp [b,U,show N=C₀*V from norm_factor V,mul_comm]
  intro u hu
  have horb : orbitSum (fun i => N.eval₂ (Int.castRingHom K) (ψ i)) =
      orbitSum (fun _ : ZMod p => N.eval₂ (Int.castRingHom K) (ψ u)) := by
    apply orbit_congr
    intro i hi
    exact (norm_orbit_constant ψ V i hi).trans (norm_orbit_constant ψ V u hu).symm
  rw [horb] at hc
  have hc' : ((p:K)-1)*N.eval₂ (Int.castRingHom K) (ψ u) = (b:K) := by
    simpa [orbitSum,Finset.card_erase_of_mem,Finset.mem_univ,Finset.card_univ,ZMod.card,
      Nat.cast_sub (Fact.out : p.Prime).one_le,nsmul_eq_mul,b] using hc
  rw [←hc',show N=C₀*V from norm_factor V]
  simp only [eval₂_mul,U,eval₂_C,Int.coe_castRingHom,Int.cast_sub,Int.cast_natCast,Int.cast_one]
  ring


private theorem no_iso_five : ∀ x y : ZMod 5, x^2+x*y+y^2=0 → x=0 ∧ y=0 := by decide

private theorem orbit_order_le (hp : 5≤p) (a b : ZMod p) (hab : ¬(a=0 ∧ b=0)) :
    (if AbelianValuation.Q a b=0 then 6 else 2) ≤ p-1 := by
  split_ifs with h
  · by_contra! hlt
    have hpr := Fact.out (p := p.Prime)
    have h56 : p=5 ∨ p=6 := by omega
    rcases h56 with rfl | rfl
    · exact hab (no_iso_five a b h)
    · exact (by decide : ¬ Nat.Prime 6) hpr
  · omega

/-- Every actual abelian projective orbit admits one integer denominator prime to p.
Orbit coefficients of positive total degree are p-integral, the residue at its
exact order is nonzero, and all terms of higher total degree vanish modulo p. -/
theorem abelian_orbit_shape (hp : 5≤p) (a b : ZMod p) (hab : ¬(a=0 ∧ b=0))
    (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) :
    let s := if AbelianValuation.Q a b=0 then 6 else 2
    let D := fun u => eigenvalue (ψ u) a b
    ∃ n : ℤ, (n : ZMod p) ≠ 0 ∧
      (∀ j : ℕ, 0<j → ∃ c : ℤ, (n:K)*orbitEntry ψ D j=(c:K)) ∧
      (∃ c : ℤ, (c : ZMod p)≠0 ∧
        (AbelianValuation.Q a b ≠ 0 → 2*AbelianValuation.Q a b*(c:ZMod p) = -(n:ZMod p)) ∧
        (n:K)*orbitEntry ψ D s=(c:K)) ∧
      (∀ j : ℕ, s<j → ∃ c : ℤ, (n:K)*orbitEntry ψ D j=(p:K)*(c:K)) := by
  intro s D
  obtain ⟨V,hv,hlead,hV⟩ := eigenvalue_orbit_factor hp a b hab ψ hψ
  obtain ⟨n,U,hn,hu,hres,hU⟩ := inverse_polynomial ψ hψ V hv
  have hnZ : n≠0 := by rintro rfl; simp at hn
  have hnK : (n:K)≠0 := Int.cast_ne_zero.mpr hnZ
  let D' := fun u => D u/(n:K)
  have hrep (u : ZMod p) (h : u≠0) : (ψ u-1)^s / D' u = U.eval₂ (Int.castRingHom K) (ψ u) := by
    have hV' : D u = (ψ u-1)^s * V.eval₂ (Int.castRingHom K) (ψ u) := hV u h
    have hf := hU u h
    have hvK : V.eval₂ (Int.castRingHom K) (ψ u) ≠ 0 := by
      intro hz; rw [hz,zero_mul] at hf; exact hnK hf
    dsimp [D']
    rw [hV',div_div_eq_mul_div]
    apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ (uniformizer_ne ψ hψ h)) hvK)).mpr
    rw [hf]; ring
  have hden (j : ℕ) : orbitEntry ψ D' j = (n:K)*orbitEntry ψ D j := by
    unfold orbitEntry orbitSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    simp only [D',div_div_eq_mul_div,mul_div_assoc',mul_comm]
  obtain ⟨hI,⟨k,hM⟩,hH⟩ := orbit_entry_shape ψ hψ (Int.castRingHom K) s
    (orbit_order_le hp a b hab) U D' hrep
  refine ⟨n,hn,?_,?_,?_⟩
  · intro j hj; rw [←hden]; exact hI j hj
  · refine ⟨((p:ℤ)-1)*U.eval 1+p*k,?_,?_,?_⟩
    · simpa using hu
    · intro hq
      rw [hres,hlead hq]; simp
    · rw [←hden]; exact hM
  · intro j hj
    obtain ⟨r,hr⟩ := hH j hj
    exact ⟨r,by simpa [hden] using hr⟩


end Normalized


/-- Coordinate map of two distinct projective linear forms on the plane. -/
def axes (a b : ZMod p) (h : a≠b) : Plane p ≃ Plane p where
  toFun z := (z.1+a*z.2,z.1+b*z.2)
  invFun z := ((b*z.1-a*z.2)/(b-a),(z.2-z.1)/(b-a))
  left_inv z := by
    rcases z with ⟨x,y⟩
    apply Prod.ext <;> dsimp <;> field_simp [sub_ne_zero.mpr h.symm] <;> ring
  right_inv z := by
    rcases z with ⟨x,y⟩
    apply Prod.ext <;> dsimp <;> field_simp [sub_ne_zero.mpr h.symm] <;> ring

theorem anisotropic_of_mod (hp : 5≤p) (h : p%3≠1) : ∀ z : Plane p, Q z=0 → z=0 := by
  rintro ⟨x,y⟩ hq
  change x^2+x*y+y^2=0 at hq
  by_cases hy : y=0
  · subst y
    simp at hq
    simp [hq]
  · exfalso
    apply h
    apply (Heisenberg.isotropic_residue hp).mp
    refine ⟨x/y,?_⟩
    unfold Heisenberg.Isotropic
    field_simp [hy]
    linear_combination y*hq

/-- In the split residue class the two actual isotropic directions support all
ten independent binomial moment coordinates on integral divisors. -/
theorem ten_moments (hp : 5≤p) (h : p%3=1) :
    ∃ (a b : ZMod p) (hn : a≠b), Heisenberg.Isotropic a ∧ Heisenberg.Isotropic b ∧
      Function.Surjective (moment (d:=5) (axes a b hn)) := by
  obtain ⟨a,ha⟩ := (Heisenberg.isotropic_residue hp).mpr h
  let b := -1-a
  have hb : Heisenberg.Isotropic b := by
    unfold Heisenberg.Isotropic at ha ⊢
    dsimp [b]; linear_combination ha
  have hn : a≠b := by
    intro he
    change a = -1-a at he
    have h₁ : 2*a+1=0 := by linear_combination he
    apply three_ne hp
    unfold Heisenberg.Isotropic at ha
    linear_combination 4*ha-(2*a+1)*h₁
  refine ⟨a,b,hn,ha,hb,divisor_moments_surjective (by omega) _ ?_⟩
  simp [axes]

end Heisenberg.AbelianPairing
