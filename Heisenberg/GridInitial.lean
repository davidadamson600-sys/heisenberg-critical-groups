import Heisenberg.GridSymbols

/-!
# The initial symbols of the three actual graph differences

The derivatives below are computed integrally on the cyclic grid. In
particular the wraparound point and the upper ladder endpoint are included.
-/

namespace Heisenberg.GridSymbols

open ScaledGrid SpectralLattice LadderPairing Polynomial
open Symbol (BlockOp shiftUnit phaseUnit scalarUnit)

noncomputable section

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime] {O R k : Type*} [CommRing O] [CommRing R] [Field k]
  {ι : O →+* R} {h : R} {ρ : R →+* k}

theorem base_shift (p : ℕ) [Fact p.Prime] (ι : O →+* R) :
    base p ι (shiftUnit (p:=p) (O:=O) : BlockOp p O) =
      LinearMap.toMatrixAlgEquiv' (shift : Op p R) := by
  ext i j
  change ι (LinearMap.toMatrixAlgEquiv' (shiftUnit (p:=p) (O:=O) : BlockOp p O) i j) = _
  rw [LinearMap.toMatrixAlgEquiv'_apply,LinearMap.toMatrixAlgEquiv'_apply]
  change ι (if i+1=j then 1 else 0) = if i+1=j then 1 else 0
  split_ifs <;> simp

theorem base_phase (ι : O →+* R) (ψ : AddChar (ZMod p) O) :
    base p ι (phaseUnit ψ : BlockOp p O) =
      LinearMap.toMatrixAlgEquiv' (phase (ι.toMonoidHom.compAddChar ψ)) := by
  ext i j
  change ι (LinearMap.toMatrixAlgEquiv' (phaseUnit ψ : BlockOp p O) i j) = _
  rw [LinearMap.toMatrixAlgEquiv'_apply,LinearMap.toMatrixAlgEquiv'_apply]
  change ι (ψ i * if i=j then 1 else 0) = ι (ψ i) * if i=j then 1 else 0
  split_ifs <;> simp

theorem center_lift (ψ : AddChar (ZMod p) O) (hψ : ι (ψ 1)=1+h^2) :
    Lift ι h 2 ((scalarUnit ψ:BlockOp p O)-1) 1 := by
  change Lift ι h 2 (algebraMap O (BlockOp p O) (ψ 1)-1) 1
  rw [Algebra.algebraMap_eq_smul_one,Lift,map_sub,base_smul,map_one (base p ι),hψ,add_smul,one_smul,
    add_sub_cancel_left,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]

theorem difference_lift [Nontrivial R] [Algebra (ZMod p) k] (hρ : ρ h=0)
    (u : BlockOp p O) (M : BlockOp p R) (B : BlockOp p k)
    (hM : base p ι u = LinearMap.toMatrixAlgEquiv' M)
    (act : ∀ f : R[X], ∃ g : R[X], M (values h f) = values h f + h • values h g ∧
      ScaledGrid.coeffs (g.map ρ) = B (ScaledGrid.coeffs (f.map ρ))) :
    ∃ A, Lift ι h 1 (u-1) A ∧ A.map ρ = LinearMap.toMatrix' B := by
  choose f hf cf using fun j : ZMod p => act (X^j.val)
  choose g dg eg cg using fun j : ZMod p => condense p hρ (f j)
  let A : Mat p R := fun i j => ScaledGrid.coeffs (g j) i
  refine ⟨A,?_,?_⟩
  · rw [Lift,map_sub,hM,map_one,sub_mul,one_mul,pow_one,Matrix.mul_smul]
    ext i j
    have he : (fun i => evaluation p h i j) = values h (X ^ j.val) := by
      funext i
      simp only [values,eval_pow,eval_X,evaluation]
    have hg : (fun i => (evaluation p h * A) i j) = values h (f j) :=
      (evaluation_coeffs h (g j) (dg j)).trans (eg j)
    have hm : (fun i => (LinearMap.toMatrixAlgEquiv' M * evaluation p h) i j) =
        M (fun i => evaluation p h i j) :=
      congrArg (fun L : Op p R => L (fun l => evaluation p h l j)) (Matrix.toLin'_toMatrix' M)
    rw [he,hf] at hm
    rw [Matrix.sub_apply,Matrix.smul_apply]
    exact congrFun ((congrArg₂ (· - ·) hm he).trans
      ((add_sub_cancel_left _ _).trans (congrArg (h • ·) hg.symm))) i
  · ext i j
    change ρ ((g j).coeff i.val) = _
    rw [←coeff_map]
    change ScaledGrid.coeffs ((g j).map ρ) i = _
    rw [cg,cf,Polynomial.map_pow,Polynomial.map_X,ScaledGrid.coeffs_monomial,LinearMap.toMatrix'_apply]

variable [Algebra (ZMod p) k]

theorem phase_lift [Nontrivial R] (hρ : ρ h=0) (ψ : AddChar (ZMod p) O)
    (hψ : ι (ψ 1)=1+h^2) :
    ∃ A, Lift ι h 1 ((phaseUnit ψ:BlockOp p O)-1) A ∧
      A.map ρ = LinearMap.toMatrix' (raise : BlockOp p k) := by
  apply difference_lift hρ _ _ _ (base_phase ι ψ)
  intro f
  refine ⟨X*f,?_,by rw [Polynomial.map_mul,Polynomial.map_X,coeffs_X]⟩
  funext i
  change (ι.toMonoidHom.compAddChar ψ) i * f.eval (grid h i) =
    f.eval (grid h i) + h*(X*f).eval (grid h i)
  rw [phase_value _ hψ,eval_mul,eval_X]
  ring

theorem shift_lift [Nontrivial R] (ι : O →+* R) (hρ : ρ h=0)
    (hc : ∑ j ∈ Finset.range p, (1+h^2)^j=0) :
    ∃ A, Lift ι h 1 ((shiftUnit (p:=p) (O:=O) : BlockOp p O)-1) A ∧
      A.map ρ = LinearMap.toMatrix' (lower (1:k) : BlockOp p k) := by
  apply difference_lift hρ _ _ _ (base_shift p ι)
  intro f
  obtain ⟨g,hg⟩ := grid_shift_action h hc f
  refine ⟨f.derivative+C h*g,?_,by simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hρ,map_zero,zero_mul,
    add_zero,←derivative_map,coeffs_derivative]⟩
  funext i
  change f.eval (grid h (i+1)) = f.eval (grid h i) + h * (f.derivative+C h*g).eval (grid h i)
  rw [hg,eval_add,eval_mul,eval_C]
  ring

/-- The eight rules required of initial symbols for the central pairing.
The character values may start in a smaller coefficient ring O. -/
theorem rules [IsDomain R] (ι : O →+* R) (h : R) (ρ : R →+* k) (ψ : AddChar (ZMod p) O)
    (hρ : ρ h=0) (hψ : ι (ψ 1)=1+h^2) (hne : 1+h^2≠1) : Rules ι h ρ ψ := by
  let χ := ι.toMonoidHom.compAddChar ψ
  have hχ : χ 1 = 1+h^2 := hψ
  have hz : (1+h^2)^p=1 := by
    rw [←hχ,←χ.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,χ.map_zero_eq_one]
  have hc : ∑ j ∈ Finset.range p, (1+h^2)^j=0 := by
    have hm := mul_geom_sum (1+h^2) p
    rw [hz,sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hne)
  have hv := evaluation_det_ne h χ hχ (by rw [hχ]; exact hne)
  have hh : h≠0 := by rintro rfl; simp at hne
  obtain ⟨S,hs,es⟩ := shift_lift ι hρ hc
  obtain ⟨M,hm,em⟩ := phase_lift hρ ψ hψ
  have hz' := center_lift ψ hψ
  have hl {i : ℕ} {u : BlockOp p O} (hu : W ψ i u) : Lift ι h i u (normalized ι h i u) :=
    normalized_lift (weight_lift hv ⟨_,hs⟩ ⟨_,hm⟩ ⟨_,hz'⟩ hu)
  refine ⟨fun hu => hl hu,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Lift.initial_eq hv hh ρ Lift.one,map_one,map_one]
  · rw [hz'.initial_eq hv hh ρ,map_one,map_one]
  · rw [hm.initial_eq hv hh ρ]
    change Matrix.toLin' (M.map ρ) = _
    rw [em,Matrix.toLin'_toMatrix']
  · rw [hs.initial_eq hv hh ρ]
    change Matrix.toLin' (S.map ρ) = _
    rw [es,Matrix.toLin'_toMatrix']
  · intro i j u v hu hv'
    rw [((hl hu).mul (hl hv')).initial_eq hv hh ρ,map_mul,map_mul]
    rfl
  · intro u v hu hv'
    rw [((hl hu).add (hl hv')).initial_eq hv hh ρ,map_add,map_add]
    rfl
  · intro s u hu
    rw [((hl hu).smul s).initial_eq hv hh ρ,matrix_smul_map,map_smul]
    rfl

end

end Heisenberg.GridSymbols
