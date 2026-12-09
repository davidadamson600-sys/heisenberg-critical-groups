import Heisenberg.AbelianPairing

namespace Heisenberg.AbelianPairing

variable {p : ℕ} [hp : Fact p.Prime]

/-- Translation in the horizontal coordinate of the integral group lattice. -/
def horizontal (p : ℕ) [Fact p.Prime] :
    Lattice.DivZero (Plane p) ≃ₗ[ℤ] Lattice.DivZero (Plane p) where
  toFun v := ⟨fun z => v.val (z-(1,0)), by
    have H (z : Plane p) : z-(1,0) = z + (-(1,0)) := sub_eq_add_neg _ _
    change (∑ z, v.val (z-(1,0)))=0
    simp_rw [H]
    exact (Equiv.sum_comp (Equiv.addRight (-(1,0):Plane p)) v.val).trans v.property⟩
  invFun v := ⟨fun z => v.val (z+(1,0)), by
    change (∑ z, v.val (z+(1,0)))=0
    exact (Equiv.sum_comp (Equiv.addRight ((1,0):Plane p)) v.val).trans v.property⟩
  left_inv v := by
    apply Subtype.ext
    funext z
    exact congrArg v.val (add_sub_cancel_right z (1,0))
  right_inv v := by
    apply Subtype.ext
    funext z
    exact congrArg v.val (sub_add_cancel z (1,0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def difference (p : ℕ) [Fact p.Prime] : Module.End ℤ (Lattice.DivZero (Plane p)) :=
  (horizontal p).toLinearMap - 1

def component (b : Bool) (v : Plane p) : ZMod p := if b then v.2 else v.1

/-- The selected coordinates are the standard axes or the two linear forms
x+ay and x+by. Horizontal translation advances each by either zero or one. -/
def Compatible (e : Plane p ≃ Plane p) : Prop :=
  ∀ b : Bool, ∃ h : ZMod p, (h=0 ∨ h=1) ∧
    ∀ v : Plane p, component b (e (v+(1,0))) = component b (e v)+h

theorem compatible_axes (a b : ZMod p) (hn : a≠b) : Compatible (axes a b hn) := by
  intro u
  refine ⟨1,Or.inr rfl,?_⟩
  intro v
  cases u <;> simp [axes,component] <;> ring

theorem compatible_refl : Compatible (Equiv.refl (Plane p)) := by
  intro u
  cases u
  · exact ⟨1,Or.inr rfl,fun _ => rfl⟩
  · exact ⟨0,Or.inl rfl,fun _ => rfl⟩

/-- Pascal's recursion remains valid across the cyclic wrap at p-1
as long as the new degree is below p. -/
theorem cyclic_pascal (x : ZMod p) (j : ℕ) (hj : j+1<p) :
    ((x+1).val.choose (j+1):ZMod p) = (x.val.choose j:ZMod p)+x.val.choose (j+1) := by
  have he : ((x.val+1:ℕ):ZMod p)=x+1 := by simp
  have hcast : ((x+1).val.choose (j+1):ZMod p)=((x.val+1).choose (j+1):ZMod p) := by
    by_cases h : x.val+1<p
    · rw [←he,ZMod.val_natCast_of_lt h]
    · have hx : x.val+1 = p := by have hl := x.val_lt; omega
      have hz := hp.out.dvd_choose_self (Nat.succ_ne_zero j) hj
      rw [←he,hx,ZMod.natCast_self,ZMod.val_zero,Nat.choose_eq_zero_of_lt (Nat.succ_pos j),
        Nat.cast_zero,(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hz]
  rw [hcast,Nat.choose_succ_succ, Nat.cast_add]

private def coeffMoment (a : Plane p → ZMod p) (c : Lattice.DivZero (Plane p)) (j : ℕ) :=
  ∑ v, (c.val v:ZMod p) * (a v).val.choose j

private theorem lower (a : Plane p → ZMod p) (h : ZMod p) (h01 : h=0 ∨ h=1)
    (ha : ∀ z, a (z+(1,0))=a z+h) (v : Lattice.DivZero (Plane p))
    (j : ℕ) (hj : j+1<p) :
    coeffMoment a (difference p v) (j+1) = h * coeffMoment a v j := by
  have shift : coeffMoment a (horizontal p v) (j+1) =
      ∑ z, (v.val z:ZMod p)*(a z+h).val.choose (j+1) := by
    unfold coeffMoment
    rw [← Equiv.sum_comp (Equiv.addRight ((1,0):Plane p))
      (fun z => ((horizontal p v).val z:ZMod p)*(a z).val.choose (j+1))]
    apply Finset.sum_congr rfl
    intro z _
    change (v.val (z+(1,0)-(1,0)):ZMod p)*(a (z+(1,0))).val.choose (j+1) = _
    rw [add_sub_cancel_right,ha]
  have diff : coeffMoment a (difference p v) (j+1) =
      coeffMoment a (horizontal p v) (j+1) - coeffMoment a v (j+1) := by
    change coeffMoment a (horizontal p v-v) _ = _
    simp [coeffMoment,sub_mul,Finset.sum_sub_distrib]
  rw [diff,shift]
  rcases h01 with rfl|rfl
  · simp [coeffMoment]
  · simp only [coeffMoment,one_mul]
    simp_rw [cyclic_pascal _ _ hj,mul_add,Finset.sum_add_distrib,add_sub_cancel_right]

private theorem vanish (a : Plane p → ZMod p) (h : ZMod p) (h01 : h=0 ∨ h=1)
    (ha : ∀ z, a (z+(1,0))=a z+h) (v : Lattice.DivZero (Plane p))
    (j n : ℕ) (hj : j<p) (hn : j≤n) :
    coeffMoment a ((difference p ^ n) v) j=0 := by
  induction j generalizing n with
  | zero =>
    have hs : ∑ z, ((difference p ^ n) v).val z=0 := ((difference p ^ n) v).property
    simpa [coeffMoment] using congrArg (Int.castRingHom (ZMod p)) hs
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ']
      change coeffMoment a (difference p ((difference p ^ n) v)) _ = 0
      rw [lower a h h01 ha _ _ hj,ih n (by omega) (by omega),mul_zero]

/-- All moments in the top pairing vanish on the appropriate
horizontal difference power of the actual integral divisor lattice. -/
theorem moment_vanish {d : ℕ} (hd : d<p) (e : Plane p ≃ Plane p) (he : Compatible e)
    (v : Lattice.DivZero (Plane p)) :
    moment (d:=d) e ((difference p ^ d) v)=0 := by
  funext j
  obtain ⟨h,h01,ha⟩ := he j.1
  have hj := j.2.isLt
  exact vanish (fun z => component j.1 (e z)) h h01 ha v (j.2.val+1) d (by omega) (by omega)

end Heisenberg.AbelianPairing
