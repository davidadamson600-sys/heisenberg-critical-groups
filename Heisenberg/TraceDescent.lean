import Heisenberg.RamifiedOrder
import Heisenberg.AbelianResidue

/-!
Descent of the residue of a sum of Galois conjugates. After the common
power of ζ − 1 has been removed, the residue of a fraction is defined
already in the cyclotomic order. This allows us to compare two denominator
calculations without choosing an embedding of a local ring into a field
of characteristic zero.
-/

namespace Heisenberg.TraceDescent
open AbelianValuation AbelianPairing TreeProduct

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]

/-- A denominator with nonzero residue in the integral cyclotomic order. -/
private def integralAt (j : Order p →+* K) (x : K) (a : ZMod p) : Prop :=
  ∃ D C : Order p, residue p D ≠ 0 ∧ j D * x = j C ∧ residue p D * a = residue p C

private theorem integral_sum {α : Type*} (j : Order p →+* K) (s : Finset α)
    (f : α → K) (a : α → ZMod p) (hf : ∀ i, integralAt j (f i) (a i)) :
    integralAt j (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,0,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨D,C,hD,hfD,haD⟩ := hf i
    obtain ⟨E,B,hE,hfE,haE⟩ := ih
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine ⟨D*E,E*C+D*B,by rw [map_mul]; exact mul_ne_zero hD hE,?_,?_⟩
    · rw [map_add,map_mul,map_mul,map_mul,←hfD,←hfE]; ring
    · rw [map_add,map_mul,map_mul,map_mul,←haD,←haE]; ring

private theorem compare_residues (j : Order p →+* K) (hj : Function.Injective j)
    {x : K} {r b : ZMod p} (hr : Reduces x r) (hb : integralAt j x b) : r = b := by
  obtain ⟨n,c,hn,hx,ha⟩ := hr
  obtain ⟨D,C,hD,hy,hb⟩ := hb
  have he : (n : Order p)*C = D*(c : Order p) := by
    apply hj
    rw [map_mul,map_mul,map_intCast,map_intCast,←hx,←hy]
    ring
  have h := congrArg (residue p) he
  rw [map_mul,map_mul,map_intCast,map_intCast,←ha,←hb] at h
  apply mul_left_cancel₀ (mul_ne_zero hn hD)
  linear_combination -h

private theorem dvd_of_zero_residue (x : Order p) (hx : residue p x = 0) :
    root p - 1 ∣ x := by
  by_contra hn
  have he : ExactPower (root p-1) x 0 := ⟨by simp,by simpa using hn⟩
  obtain ⟨y,hy,hr⟩ := (order_iff_unit_residue _ _).mp he
  exact hr (by simpa [hy] using hx)

variable {R k : Type*} [CommRing R] [IsDomain R] [Field k] [Algebra (ZMod p) k]

open Polynomial in
omit [IsDomain R] in
/-- Both maps agree on the integral order because they agree on the image
of the polynomial variable and on the integers. -/
theorem residue_compatibility (ι : Order p →+* R) (ρ : R →+* k) (h : R)
    (hρ : ρ h = 0) (hroot : ι (root p) = 1+h^2) (x : Order p) :
    ρ (ι x) = algebraMap (ZMod p) k (residue p x) := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  let q := Ideal.Quotient.mk (geomIdeal p)
  have he : (ρ.comp ι).comp q = ((algebraMap (ZMod p) k).comp (residue p)).comp q := by
    apply Polynomial.ringHom_ext
    · intro n
      simp [q,show C n = (n:ℤ[X]) by simp]
    · simp only [RingHom.comp_apply,show q X = root p from rfl,hroot,residue_root]
      simp [hρ]
  exact DFunLike.congr_fun he f

/-- Dividing by the displayed power in a ramified domain implies division
in the original order and identifies the quotient under the ring map. -/
theorem extract (ι : Order p →+* R) (ρ : R →+* k) (h : R) (hn : h≠0) (hρ : ρ h=0)
    (hroot : ι (root p) = 1+h^2)
    (hres : ∀ x, ρ (ι x) = algebraMap (ZMod p) k (residue p x))
    (N : Order p) (d : ℕ) (w : R) (hN : ι N = h^(2*d)*w) :
    ∃ X : Order p, N = (root p-1)^d * X ∧ ι X = w := by
  induction d generalizing N with
  | zero => exact ⟨N,by simp,by simpa using hN⟩
  | succ d ih =>
    have he : residue p N = 0 := by
      apply (algebraMap (ZMod p) k).injective
      rw [←hres,hN,map_mul,map_pow,hρ,zero_pow (by omega : 2*(d+1)≠0),zero_mul,map_zero]
    obtain ⟨A,hA⟩ := dvd_of_zero_residue N he
    have hA' : ι A = h^(2*d)*w := by
      rw [hA,map_mul,map_sub,map_one,hroot,add_sub_cancel_left,
        Nat.mul_succ,add_comm (2*d),pow_add,mul_assoc] at hN
      exact mul_left_cancel₀ (pow_ne_zero 2 hn) hN
    obtain ⟨X,hX,hX'⟩ := ih A hA'
    exact ⟨X,by rw [hA,hX,pow_succ',mul_assoc],hX'⟩

private theorem conjugate_fraction (j : Order p →+* K) (hj : Function.Injective j)
    (N δ : Order p) (d : ℕ) (hd : ExactPower (root p-1) δ d)
    (X Y : Order p) (hX : N = (root p-1)^d*X) (hY : δ = (root p-1)^d*Y)
    (hy : residue p Y ≠ 0) (s : ZMod p) (hs : s≠0) :
    integralAt j (j (conjugate s hs N) / j (conjugate s hs δ))
      (residue p X / residue p Y) := by
  have hne : j (conjugate s hs δ) ≠ 0 := by
    intro h
    have hz : conjugate s hs δ = 0 := hj (by rwa [map_zero])
    exact (conjugate_order s hs hd).2 (by rw [hz]; exact dvd_zero _)
  have hu : j (conjugate s hs Y) ≠ 0 := by
    intro hz
    exact hne (by rw [hY,map_mul,map_mul,hz,mul_zero])
  have hn : j (conjugate s hs ((root p-1)^d)) ≠ 0 := by
    intro hz
    exact hne (by rw [hY,map_mul,map_mul,hz,zero_mul])
  refine ⟨conjugate s hs Y,conjugate s hs X,by rwa [conjugate_residue],?_,?_⟩
  · rw [hX,hY,map_mul,map_mul,map_mul,map_mul,mul_div_mul_left _ _ hn,mul_div_cancel₀ _ hu]
  · rw [conjugate_residue,conjugate_residue,mul_div_cancel₀ _ hy]

/-- In residue characteristic p the trace of a fraction integral at ζ−1
is minus its residue, since all p−1 nonzero characters give the same value. -/
theorem trace_residue (j : Order p →+* K) (hj : Function.Injective j)
    (ι : Order p →+* R) (ρ : R →+* k) (h : R) (hn : h≠0) (hρ : ρ h=0)
    (hroot : ι (root p) = 1+h^2)
    (hres : ∀ x, ρ (ι x) = algebraMap (ZMod p) k (residue p x))
    (N δ : Order p) (d : ℕ) (hd : ExactPower (root p-1) δ d)
    (w u : R) (hN : ι N = h^(2*d)*w) (hδ : ι δ = h^(2*d)*u) (hu : ρ u ≠ 0)
    (r : ZMod p) (hr : Reduces (∑ s : {s : ZMod p // s≠0},
      j (conjugate s.val s.property N) / j (conjugate s.val s.property δ)) r) :
    algebraMap (ZMod p) k r = -(ρ w / ρ u) := by
  obtain ⟨X,hX,hx⟩ := extract ι ρ h hn hρ hroot hres N d w hN
  obtain ⟨Y,hY,hy⟩ := extract ι ρ h hn hρ hroot hres δ d u hδ
  have hy' : residue p Y ≠ 0 := by
    intro hz
    exact hu (by rw [←hy,hres,hz,map_zero])
  let f := fun s : {s : ZMod p // s≠0} =>
    j (conjugate s.val s.property N) / j (conjugate s.val s.property δ)
  let a := residue p X / residue p Y
  have hall := integral_sum j Finset.univ f (fun _ => a)
    (fun s => conjugate_fraction j hj N δ d hd X Y hX hY hy' s.val s.property)
  have he := compare_residues j hj hr hall
  have hc : Fintype.card {s : ZMod p // s≠0} = p-1 := by simp [Fintype.card_subtype_compl]
  rw [Finset.sum_const,Finset.card_univ,hc] at he
  have hneg : (p-1) • a = -a := by
    rw [eq_neg_iff_add_eq_zero,←succ_nsmul,Nat.sub_add_cancel hp.out.pos,
      nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rw [he,hneg,map_neg,←hx,←hy,hres,hres]
  exact congrArg Neg.neg (map_div₀ (algebraMap (ZMod p) k) _ _)

end Heisenberg.TraceDescent
