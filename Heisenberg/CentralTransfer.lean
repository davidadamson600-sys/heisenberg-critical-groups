import Heisenberg.Transfer
import Heisenberg.TreeValuation

namespace Heisenberg.Transfer

open AbelianValuation InversePairing TreeProduct Matrix

variable {p : ℕ} [hp' : Fact p.Prime]

private theorem product_two {K : Type*} [Field K] [CharZero K] (hp : 5 ≤ p)
    (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) : (∏ i, (1 + ψ i)) = 2 := by
  have hn (u : ZMod p) (hu : u≠0) : ψ u ≠ 1 := by
    intro h
    have hall (w : ZMod p) : ψ (w*u) = 1 := by
      simpa [nsmul_eq_mul,h] using ψ.map_nsmul_eq_pow w.val u
    apply hψ
    ext v
    change ψ v = 1
    simpa [div_mul_cancel₀ v hu] using hall (v/u)
  let D := {i : ZMod p // i≠0}
  let double : D → D := fun u => ⟨2*u.val,mul_ne_zero (two_ne hp) u.property⟩
  have hd : Function.Injective double := fun u v h =>
    Subtype.ext (mul_left_cancel₀ (two_ne hp) (congrArg Subtype.val h))
  let e := Equiv.ofBijective double (Finite.injective_iff_bijective.mp hd)
  have hunit : (∏ i : D, (1 - ψ i.val)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hn i.val i.property).symm)
  have hc : (∏ i : D, (1 + ψ i.val)) = 1 := by
    apply mul_left_cancel₀ hunit
    rw [mul_one,←Finset.prod_mul_distrib]
    refine (Finset.prod_congr rfl ?_).trans (e.prod_comp (fun i => 1 - ψ i.val))
    intro i _
    change (1-ψ i.val)*(1+ψ i.val) = 1-ψ (2*i.val)
    rw [two_mul,ψ.map_add_eq_mul]
    ring
  rw [←(Equiv.optionSubtypeNe (0:ZMod p)).prod_comp (fun i => 1+ψ i),Fintype.prod_option]
  simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some,ψ.map_zero_eq_one]
  change (1+1) * (∏ i : D, (1+ψ i.val)) = 2
  rw [hc,mul_one]
  ring

theorem central_det_field {K : Type*} [Field K] [CharZero K] (hp : 5 ≤ p)
    (ζ : K) (hz : ζ^p = 1) (hne : ζ≠1) (t : ZMod p) :
    (centralMatrix ζ t 1).det = (product (centralStep ζ t) p).trace - 4 := by
  let a := fun i : ZMod p => 1 + ζ^(i+t).val
  let b := fun i : ZMod p => 6 - ζ^i.val - ζ^(-i).val
  let c := fun i : ZMod p => 1 + ζ^(-i+1-t).val
  have hbase : (∏ i : ZMod p, (1 + ζ^i.val)) = 2 :=
    product_two hp (rootChar ζ hz) (rootChar_nonzero hz hne)
  have ha : (∏ i, a i) = 2 :=
    (Equiv.prod_comp (Equiv.addRight t) (fun i => 1 + ζ^i.val)).trans hbase
  have hc : (∏ i, c i) = 2 := by
    simpa [c,sub_eq_add_neg] using (((Equiv.neg (ZMod p)).trans ((Equiv.addRight 1).trans
      (Equiv.addRight (-t)))).prod_comp (fun i => 1 + ζ^i.val)).trans hbase
  have ha' : ∀ i, a i ≠ 0 := by
    have h : (∏ i, a i) ≠ 0 := by rw [ha]; norm_num
    exact fun i => Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
  have hm : centralMatrix ζ t 1 = cyclic a b c := by ext i j; simp [centralMatrix,cyclic,a,b,c]
  rw [hm,cyclic_det hp a b c ha',ha,hc]
  change (product (centralStep ζ t) p).trace - 2 - 2 = _
  ring

private theorem map_steps {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (ζ : R) (t : ZMod p) (n : ℕ) :
    f.mapMatrix (product (centralStep ζ t) n) = product (centralStep (f ζ) t) n := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    have h : f.mapMatrix (centralStep ζ t n) = centralStep (f ζ) t n := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [centralStep,map_ofNat]
    simp only [product,map_mul,h,ih]

/-- The transfer formula descends to the integral cyclotomic order. -/
theorem central_det (hp : 5 ≤ p) (t : ZMod p) :
    (centralMatrix (root p) t 1).det = (product (centralStep (root p) t) p).trace - 4 := by
  letI := order_domain p
  letI := order_charZero p
  let f := algebraMap (Order p) (FractionRing (Order p))
  have inj : Function.Injective f := IsFractionRing.injective _ _
  have hz : (f (root p))^p = 1 := by rw [←map_pow,root_power,map_one]
  have hn : f (root p) ≠ 1 := fun h => root_ne_one p (inj (by simpa using h))
  apply inj
  rw [RingHom.map_det,map_centralMatrix,central_det_field hp _ hz hn,map_sub,map_ofNat]
  congr 1
  rw [←map_steps, Matrix.trace_fin_two, Matrix.trace_fin_two,map_add]
  rfl

end Heisenberg.Transfer
