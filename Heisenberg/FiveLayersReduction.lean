import Heisenberg.FiveLayersData
import Heisenberg.GreenLayer

namespace Heisenberg.Five.Layers

abbrev ModCoker {ι : Type*} [Fintype ι] (M : Matrix ι ι S) :=
  (ι → S) ⧸ LinearMap.range M.mulVecLin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def modMatrix (A : Matrix ι ι ℤ) := A.map (Int.castRingHom S)

private theorem cast_action (A : Matrix ι ι ℤ) (v : ι → ℤ) :
    GreenLayer.reduce 125 (A.mulVecLin v) = (modMatrix A).mulVecLin (GreenLayer.reduce 125 v) := by
  funext i
  simp [modMatrix, GreenLayer.reduce,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]

private def redCoker (A : Matrix ι ι ℤ) : MatrixCoker A →ₗ[ℤ] ModCoker (modMatrix A) :=
  (LinearMap.range A.mulVecLin).liftQ
    (((LinearMap.range (modMatrix A).mulVecLin).mkQ.restrictScalars ℤ).comp (GreenLayer.reduce 125))
    (by rintro _ ⟨v,rfl⟩; apply (Submodule.Quotient.mk_eq_zero _).mpr
        exact ⟨GreenLayer.reduce 125 v,(cast_action A v).symm⟩)

private theorem red_surj (A : Matrix ι ι ℤ) : Function.Surjective (redCoker A) := by
  intro z
  refine Submodule.Quotient.induction_on _ z ?_
  intro a
  choose v hv using fun i => ZMod.intCast_surjective (a i)
  refine ⟨(LinearMap.range A.mulVecLin).mkQ v, ?_⟩
  exact congrArg (LinearMap.range (modMatrix A).mulVecLin).mkQ (funext hv)

private theorem red_ker (A : Matrix ι ι ℤ) (x : MatrixCoker A) (hx : redCoker A x = 0) :
    ∃ y : MatrixCoker A, (125:ℕ) • y = x := by
  revert hx
  refine Submodule.Quotient.induction_on _ x ?_
  intro a ha
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp ha
  choose v hv using fun i => ZMod.intCast_surjective (b i)
  have he : GreenLayer.reduce 125 (A.mulVecLin v) = GreenLayer.reduce 125 a := by
    rw [cast_action,show GreenLayer.reduce 125 v = b from funext hv]
    exact hb
  have hd (i : ι) : (125:ℤ) ∣ a i - (A.mulVecLin v) i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 125).mp
    rw [Int.cast_sub,sub_eq_zero]
    exact (congrFun he i).symm
  choose w hw using hd
  have hvec : a-A.mulVecLin v = (125:ℕ) • w := by
    funext i
    simpa [nsmul_eq_mul] using hw i
  let q := (LinearMap.range A.mulVecLin).mkQ
  have hz : q (A.mulVecLin v) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩
  refine ⟨q w,?_⟩
  change (125:ℕ) • q w = q a
  rw [←map_nsmul,←hvec,map_sub,hz,sub_zero]

private theorem killed_mod (A : Matrix ι ι S) (z : ModCoker A) : (125:ℕ) • z = 0 := by
  refine Submodule.Quotient.induction_on _ z ?_
  intro a
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨0,?_⟩
  rw [map_zero]
  funext i
  change 0 = (125:ℕ) • a i
  simp [nsmul_eq_mul,show (125:S) = 0 by decide]

/-- The p-primary part is identified with the modulus-125 presentation using a
prime-to-five integer denominator from the independently verified Green equation. -/
noncomputable def primaryModEquiv (t : ZMod 5) (d r : ℕ)
    (hd : ∀ x : CriticalGroup 5 t, (125*d) • x = 0)
    (hr : d*r = 1+(d*r/125)*125) :
    Primary 5 t ≃+ ModCoker (modMatrix (reducedLaplacian 5 t)) := by
  let A := reducedLaplacian 5 t
  let F := (redCoker A).toAddMonoidHom.comp (pPrimary 5 (CriticalGroup 5 t)).subtype
  have hprimary (y : CriticalGroup 5 t) : d • y ∈ pPrimary 5 (CriticalGroup 5 t) := by
    refine ⟨3,?_⟩
    rw [←mul_smul]; exact hd y
  have inverse {G : Type} [AddCommGroup G] (z : G) (hz : (125:ℕ) • z=0) : (d*r) • z=z := by
    rw [hr,add_smul,one_smul,mul_smul,hz,smul_zero,add_zero]
  refine AddEquiv.ofBijective F ⟨?_,?_⟩
  · apply (AddMonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro x hx
    have hzero : F x=0 := hx
    obtain ⟨y,hy⟩ := red_ker A x.val hzero
    have hann : (125:ℕ) • x=0 :=
      AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp (dvd_of_eq (all_exponents t)) x
    have hdx : d • x.val = 0 := by
      rw [←hy,←mul_smul,Nat.mul_comm]; exact hd y
    change x=0
    apply Subtype.ext
    calc
      x.val = (d*r) • x.val := (inverse x.val (congrArg Subtype.val hann)).symm
      _ = 0 := by rw [Nat.mul_comm,mul_smul,hdx,smul_zero]
  · intro b
    obtain ⟨y,hy⟩ := red_surj A b
    refine ⟨⟨d • (r • y),hprimary _⟩,?_⟩
    change redCoker A (d • (r • y))=b
    rw [←mul_smul,map_nsmul,hy,inverse b (killed_mod _ b)]

end Heisenberg.Five.Layers
