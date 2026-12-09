import Heisenberg.GridBase
import Mathlib.Tactic.Module
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Fin

/-!
# The integral scaled polynomial lattice of a central Fourier block

Evaluation is used only as an intertwiner. The polynomial lifts are constructed
before reduction and before any change of basis over the fraction field. In
particular, division by the Vandermonde determinant is unnecessary in the
construction of the integral normalized matrix.
-/

namespace Heisenberg.ScaledGrid

open Polynomial SpectralLattice

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {R k : Type*} [CommRing R] [Field k]

abbrev Op (p : ℕ) (R : Type*) [CommRing R] := Module.End R (ZMod p → R)

def values (h : R) (f : R[X]) (i : ZMod p) : R := f.eval (grid h i)

/-- A lifted operator acts as the identity on the polynomial residue. -/
private def Close (h : R) (ρ : R →+* k) (U : Op p R) : Prop :=
  ∀ f : R[X], ∃ g : R[X], U (values h f) = values h g ∧ g.map ρ = f.map ρ

/-- A first-order expansion, with the complete polynomial remainder absorbed
in g. Its projection is specified on the whole polynomial ring. -/
private def First (h : R) (ρ : R →+* k) (U : Op p R) (D : k[X] → k[X]) : Prop :=
  ∀ f : R[X], ∃ g : R[X], U (values h f) = values h f + h • values h g ∧
    g.map ρ = D (f.map ρ)

variable {h : R} {ρ : R →+* k} {U V : Op p R} {D E : k[X] → k[X]}

private theorem First.close (a : First h ρ U D) (hρ : ρ h = 0) : Close h ρ U := by
  intro f
  obtain ⟨g,hg,_⟩ := a f
  exact ⟨f + C h * g,by rw [hg]; ext i; simp [values],by simp [hρ]⟩

private theorem Close.mul (a : Close h ρ U) (b : Close h ρ V) : Close h ρ (U*V) := by
  intro f
  obtain ⟨g,hg,cg⟩ := b f
  obtain ⟨l,hl,cl⟩ := a g
  exact ⟨l,by rw [Module.End.mul_apply,hg,hl],cl.trans cg⟩

private theorem Close.pow (a : Close h ρ U) (n : ℕ) : Close h ρ (U^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun f => ⟨f,rfl,rfl⟩
  | succ n ih => rw [pow_succ]; exact ih.mul a

private theorem First.mul (a : First h ρ U D) (b : First h ρ V E) (hρ : ρ h = 0) :
    First h ρ (U*V) (fun f => D f + E f) := by
  intro f
  obtain ⟨g,hg,cg⟩ := b f
  obtain ⟨l,hl,cl⟩ := a f
  obtain ⟨w,hw,cw⟩ := a.close hρ g
  refine ⟨l+w,?_,by simp [cl,cw,cg]⟩
  rw [Module.End.mul_apply,hg,map_add,map_smul,hl,hw]
  ext i
  simp [values,mul_add,add_assoc]

/-- The two terms of degree one cancel exactly in a symmetric difference.
The inverse need only act as the identity on the residual lattice. -/
private theorem First.symmetric (a : First h ρ U D) (b : Close h ρ V)
    (inv : ∀ x, V (U x) = x) (f : R[X]) :
    ∃ g : R[X], U (values h f) + V (values h f) - (2:R) • values h f =
      h^2 • values h g ∧ g.map ρ = D (D (f.map ρ)) := by
  obtain ⟨v,hv,cv⟩ := a f
  obtain ⟨w,hw,cw⟩ := a v
  obtain ⟨g,hg,cg⟩ := b w
  have e := inv (values h f)
  have d := inv (values h v)
  rw [hv,map_add,map_smul] at e
  rw [hw,map_add,map_smul,hg] at d
  refine ⟨g,?_,by rw [cg,cw,cv]⟩
  rw [hv,eq_sub_of_add_eq e,eq_sub_of_add_eq d]
  module

def shift : Op p R where
  toFun f i := f (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def phase (ψ : AddChar (ZMod p) R) : Op p R where
  toFun f i := ψ i * f i
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

def scalar (c : R) : Op p R := c • (1 : Op p R)

theorem phase_value (ψ : AddChar (ZMod p) R) (hψ : ψ 1 = 1+h^2) (i : ZMod p) :
    ψ i = 1 + h * grid h i := by
  rw [←grid_phase,←hψ,←ψ.map_nsmul_eq_pow]
  simp [nsmul_eq_mul]

private theorem shift_first (hρ : ρ h = 0)
    (hc : ∑ j ∈ Finset.range p, (1+h^2)^j = 0) :
    First h ρ (shift (p:=p)) derivative := by
  intro f
  obtain ⟨g,hg⟩ := grid_shift_action h hc f
  refine ⟨f.derivative+C h*g,?_,by simp [hρ,derivative_map]⟩
  funext i
  change f.eval (grid h (i+1)) = f.eval (grid h i) + h * (f.derivative+C h*g).eval (grid h i)
  rw [hg,eval_add,eval_mul,eval_C]
  ring

private theorem phase_first (ψ : AddChar (ZMod p) R) (hψ : ψ 1 = 1+h^2) (ρ : R →+* k) :
    First h ρ (phase ψ) (fun f => X*f) := by
  intro f
  refine ⟨X*f,?_,by simp⟩
  funext i
  change ψ i * f.eval (grid h i) = f.eval (grid h i) + h * (X*f).eval (grid h i)
  rw [phase_value ψ hψ,eval_mul,eval_X]
  ring

private theorem scalar_first (ψ : AddChar (ZMod p) R) (hψ : ψ 1 = 1+h^2)
    (hρ : ρ h = 0) (t : ZMod p) : First h ρ (scalar (p:=p) (ψ t)) (fun _ => 0) := by
  intro f
  refine ⟨C (grid h t)*f,?_,by simp [grid,hρ]⟩
  funext i
  change ψ t * f.eval (grid h i) = f.eval (grid h i) + h * (C (grid h t)*f).eval (grid h i)
  rw [phase_value ψ hψ,eval_mul,eval_C]
  ring

theorem shift_pow (f : ZMod p → R) (n : ℕ) (i : ZMod p) :
    ((shift^n : Op p R) f) i = f (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change ((shift^n : Op p R) f) (i+1) = _
    rw [ih,Nat.cast_succ]
    congr 1
    ring

theorem phase_pow (ψ : AddChar (ZMod p) R) (f : ZMod p → R) (n : ℕ) (i : ZMod p) :
    ((phase ψ)^n) f i = ψ (n • i) * f i := by
  rw [ψ.map_nsmul_eq_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    change ψ i * ((phase ψ)^n) f i = _
    rw [ih,pow_succ',mul_assoc]

private theorem pred_cast : ((p-1:ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub (Fact.out : p.Prime).one_le,ZMod.natCast_self,Nat.cast_one,zero_sub]

theorem shift_back (f : ZMod p → R) (i : ZMod p) :
    ((shift^(p-1) : Op p R) f) i = f (i-1) := by
  rw [shift_pow,pred_cast,sub_eq_add_neg]

theorem phase_back (ψ : AddChar (ZMod p) R) (f : ZMod p → R) (i : ZMod p) :
    ((phase ψ)^(p-1)) f i = ψ (-i) * f i := by
  rw [phase_pow,nsmul_eq_mul,pred_cast,neg_one_mul]

private theorem shift_left (f : ZMod p → R) : (shift^(p-1) : Op p R) (shift f) = f := by
  funext i
  rw [shift_back]
  change f (i-1+1) = f i
  rw [sub_add_cancel]

private theorem phase_left (ψ : AddChar (ZMod p) R) (f : ZMod p → R) :
    ((phase ψ)^(p-1)) (phase ψ f) = f := by
  funext i
  rw [phase_back]
  change ψ (-i) * (ψ i * f i) = f i
  rw [←mul_assoc,←ψ.map_add_eq_mul,neg_add_cancel,ψ.map_zero_eq_one,one_mul]

private theorem scalar_left (ψ : AddChar (ZMod p) R) (t : ZMod p) (f : ZMod p → R) :
    scalar (ψ (-t)) (scalar (ψ t) f) = f := by
  funext i
  change ψ (-t) * (ψ t * f i) = f i
  rw [←mul_assoc,←ψ.map_add_eq_mul,neg_add_cancel,ψ.map_zero_eq_one,one_mul]

/-- The signed graph operator at zero y-frequency and central character ψ. -/
def signed (ψ : AddChar (ZMod p) R) (t : ZMod p) (f : ZMod p → R) (i : ZMod p) : R :=
  (ψ i + ψ (-i) - 6) * f i + (1+ψ (i+t))*f (i+1) + (1+ψ (-i+1-t))*f (i-1)

/-- The exact leading polynomial before reducing the nodal relation to X^p. -/
noncomputable def principal (f : k[X]) : k[X] :=
  X*(X*f)+derivative (derivative f)+(X*(X*f+derivative f)+derivative (X*f+derivative f))

/-- Uniform in t, including both exceptional twists. The result is an identity
of actual grid evaluations on every input polynomial. -/
theorem signed_normalization (hρ : ρ h = 0) (ψ : AddChar (ZMod p) R)
    (hψ : ψ 1 = 1+h^2) (hc : ∑ j ∈ Finset.range p, (1+h^2)^j = 0)
    (t : ZMod p) (f : R[X]) :
    ∃ g : R[X], signed ψ t (values h f) = h^2 • values h g ∧
      g.map ρ = principal (f.map ρ) := by
  let S := (shift : Op p R)
  let M := phase ψ
  let F := scalar (p:=p) (ψ t)
  let B := scalar (p:=p) (ψ (-t))
  have a : First h ρ S derivative := shift_first hρ hc
  have b : First h ρ M (fun f => X*f) := phase_first ψ hψ ρ
  have c : First h ρ F (fun _ => 0) := scalar_first ψ hψ hρ t
  have d : First h ρ B (fun _ => 0) := scalar_first ψ hψ hρ (-t)
  have e := (b.mul a hρ)
  have r := (c.mul e hρ)
  have cs := (a.close hρ).pow (p-1)
  have cm := (b.close hρ).pow (p-1)
  have ci := (cs.mul cm).mul (d.close hρ)
  have inv (v : ZMod p → R) : (S^(p-1)*M^(p-1)*B) ((F*(M*S)) v) = v := by
    simp only [S,M,B,F,Module.End.mul_apply,scalar_left,phase_left,shift_left]
  obtain ⟨g₁,h₁,c₁⟩ := b.symmetric cm (phase_left ψ) f
  obtain ⟨g₂,h₂,c₂⟩ := a.symmetric cs shift_left f
  obtain ⟨g₃,h₃,c₃⟩ := r.symmetric ci inv f
  refine ⟨g₁+g₂+g₃,?_,by simp only [Polynomial.map_add,c₁,c₂,c₃,zero_add,principal]⟩
  have sumval : values h (g₁+g₂+g₃) = (values h g₁ : ZMod p → R)+values h g₂+values h g₃ := by
    ext i
    simp [values]
  rw [sumval,smul_add,smul_add,←h₁,←h₂,←h₃]
  funext i
  simp only [S,M,B,F,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Module.End.mul_apply,shift_back,phase_back]
  change signed ψ t (values h f) i =
    ψ i * values h f i + ψ (-i) * values h f i - 2 * values h f i +
      (values h f (i+1) + values h f (i-1) - 2 * values h f i) +
      (ψ t * (ψ i * values h f (i+1)) + ψ (-(i-1)) * (ψ (-t) * values h f (i-1)) -
        2 * values h f i)
  rw [signed,show -i+1-t= -(i-1)+(-t) by ring,ψ.map_add_eq_mul,ψ.map_add_eq_mul]
  ring

end Heisenberg.ScaledGrid
