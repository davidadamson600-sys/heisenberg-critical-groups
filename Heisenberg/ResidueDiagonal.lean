import Heisenberg.ResidueTransfer

/-! Cardinality of the kernel of powers of central differences. This avoids
any diagonalization over a field of characteristic zero. -/

namespace Heisenberg.ResidueTransfer

variable {D : Type*} [CommRing D]

private abbrev Null (a : D) := {x : D // a*x = 0}

private theorem one_step [Finite D] (a : D) (n : ℕ) :
    Nat.card (Null (a^(n+1))) ≤ Nat.card (Null (a^n)) * Nat.card (Null a) := by
  let f : Null (a^(n+1)) → Null a := fun x =>
    ⟨a^n*x.val,by rw [←mul_assoc,←pow_succ',x.property]⟩
  letI : Nonempty (Null (a^(n+1))) := ⟨⟨0,mul_zero _⟩⟩
  let g := Function.invFun f
  have hg (x : Null (a^(n+1))) : f (g (f x)) = f x := Function.invFun_eq ⟨x,rfl⟩
  let lift : Null (a^(n+1)) → Null (a^n) × Null a := fun x =>
    (⟨x.val - (g (f x)).val, by
       rw [mul_sub,sub_eq_zero]
       exact congrArg Subtype.val (hg x).symm⟩,f x)
  have hinj : Function.Injective lift := by
    intro x y h
    have hy : f x = f y := congrArg Prod.snd h
    have hx : x.val - (g (f x)).val = y.val - (g (f y)).val :=
      congrArg (fun z => z.1.val) h
    rw [hy] at hx
    apply Subtype.ext
    simpa using congrArg (fun z => z + (g (f y)).val) hx
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective lift hinj

private theorem fixed_card (r : D) (θ : (ZMod 19 → ZMod 19) ≃+ D)
    (shift : ShiftLaw r θ) : Nat.card (Null (r-1)) = 19 := by
  have he (x : Null (r-1)) : ∀ z, θ.symm x.val z = θ.symm x.val 0 := by
    let u := θ.symm x.val
    have hstep : (fun z => u (z+1)) = u := by
      apply θ.injective
      rw [shift,show (1:ZMod 19).val=1 by decide,pow_one,
        show θ u = x.val from θ.apply_symm_apply _]
      exact sub_eq_zero.mp (by simpa [sub_mul] using x.property)
    have hc (n : ℕ) : u (n:ZMod 19) = u 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ]
        exact (congrFun hstep _).trans ih
    intro z
    simpa only [ZMod.natCast_zmod_val] using hc z.val
  let e : Null (r-1) ≃ ZMod 19 :=
    { toFun := fun x => θ.symm x.val 0
      invFun := fun c => ⟨θ (fun _ => c),by
        have hc := shift 1 (fun _ => c)
        rw [show (1:ZMod 19).val=1 by decide,pow_one] at hc
        rw [sub_mul,one_mul,sub_eq_zero]
        exact hc.symm⟩
      left_inv := fun x => Subtype.ext (by
        change θ (fun _ => θ.symm x.val 0) = x.val
        rw [show (fun _ => θ.symm x.val 0) = θ.symm x.val from (funext (he x)).symm]
        exact θ.apply_symm_apply _)
      right_inv := fun c => by simp }
  rw [Nat.card_congr e, Nat.card_zmod]

/-- Each kernel grows by a factor of at most q. If the entire ring has
q^p elements and the p-th power vanishes, every step must attain the bound. -/
theorem cyclic_kernel_card {q p : ℕ} (hq : 0 < q) [Finite D] (a : D)
    (hbase : Nat.card {x : D // a*x=0} = q) (hcard : Nat.card D = q^p)
    (hnil : a^p = 0) (d : ℕ) (hd : d ≤ p) :
    Nat.card {x : D // a^d * x=0} = q^d := by
  have bound (m n : ℕ) : Nat.card (Null (a^(m+n))) ≤ Nat.card (Null (a^m))*q^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.add_succ,pow_succ q,←mul_assoc]
      exact (one_step a (m+n)).trans
        (Nat.mul_le_mul ih (hbase).le)
  have hzero : Nat.card (Null (a^0)) = 1 := by
    let e : Null (a^0) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0,mul_zero _⟩
        left_inv := fun x => Subtype.ext (by simpa using x.property.symm)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    simp
  have htop : Nat.card (Null (a^p)) = q^p := by
    let e : Null (a^p) ≃ D :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x,by rw [show a^p=0 from hnil,zero_mul]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e,hcard]
  apply le_antisymm
  · simpa only [Nat.zero_add,hzero,one_mul] using bound 0 d
  · have h := bound d (p-d)
    rw [Nat.add_sub_of_le hd,htop] at h
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (p-d))
    rw [←pow_add,Nat.add_sub_of_le hd]
    exact h

/-- The shift has a one-dimensional fixed space. Each kernel can grow by
at most a factor 19, and growth to the entire space forces equality throughout. -/
theorem kernel_card_pow (r : D) (θ : (ZMod 19 → ZMod 19) ≃+ D)
    (shift : ShiftLaw r θ) (hnil : (r-1)^19 = 0) (d : ℕ) (hd : d≤19) :
    Nat.card {x : D // (r-1)^d * x = 0} = 19^d := by
  letI : Finite D := Finite.of_equiv _ θ.toEquiv
  refine cyclic_kernel_card (by decide : 0 < 19) (r-1) (fixed_card r θ shift) ?_ hnil d hd
  rw [Nat.card_congr θ.toEquiv.symm,Nat.card_fun,Nat.card_zmod]

/-- The size of the kernel of a diagonal matrix in the central coefficient ring. -/
theorem diagonal_card (r : D) (θ : (ZMod 19 → ZMod 19) ≃+ D)
    (shift : ShiftLaw r θ) (hnil : (r-1)^19 = 0) (d : Fin 38 → ℕ) (hd : ∀ i, d i ≤ 19) :
    Nat.card (LinearMap.ker (Matrix.diagonal (fun i => (r-1)^d i)).mulVecLin) =
      19^(∑ i, d i) := by
  let f := fun i => (r-1)^d i
  let e : LinearMap.ker (Matrix.diagonal f).mulVecLin ≃ ((i : Fin 38) → Null (f i)) :=
    { toFun := fun x i => ⟨x.val i,by
        have h : (Matrix.diagonal f).mulVec x.val = 0 := x.property
        exact (Matrix.mulVec_diagonal f x.val i).symm.trans (congrFun h i)⟩
      invFun := fun x => ⟨fun i => (x i).val,by
        change (Matrix.diagonal f).mulVec (fun i => (x i).val) = 0
        funext i
        rw [Matrix.mulVec_diagonal]
        exact (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_pi,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => kernel_card_pow r θ shift hnil (d i) (hd i)

/-- An injective left factor does not change the closing kernel. -/
theorem mul_diagonal_card (r : D) (θ : (ZMod 19 → ZMod 19) ≃+ D)
    (shift : ShiftLaw r θ) (hnil : (r-1)^19 = 0) (d : Fin 38 → ℕ) (hd : ∀ i, d i ≤ 19)
    (V : Matrix (Fin 38) (Fin 38) D) (hinj : Function.Injective V.mulVec) :
    Nat.card (LinearMap.ker (V * Matrix.diagonal (fun i => (r-1)^d i)).mulVecLin) =
      19^(∑ i, d i) := by
  let B := Matrix.diagonal (fun i => (r-1)^d i)
  have he : LinearMap.ker (V*B).mulVecLin = LinearMap.ker B.mulVecLin := by
    ext x
    change (V*B).mulVec x = 0 ↔ B.mulVec x = 0
    rw [←Matrix.mulVec_mulVec]
    exact ⟨fun h => hinj (h.trans (Matrix.mulVec_zero V).symm),
      fun h => by rw [h,Matrix.mulVec_zero]⟩
  rw [he]
  exact diagonal_card r θ shift hnil d hd

end Heisenberg.ResidueTransfer
