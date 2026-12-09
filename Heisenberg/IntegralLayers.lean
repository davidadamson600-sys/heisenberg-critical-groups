import Heisenberg.GreenLayer
import Heisenberg.InvariantFactors
import Heisenberg.PrimaryOrder

/-!
Two successive images of a scaled inverse on the original integer lattice.
Working with integral maps avoids splitting the regular representation over
the residue ring.
-/

namespace Heisenberg.IntegralLayers

open GreenLayer

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [hp : Fact p.Prime]

/-- The image obtained by reducing integral columns, with integral coefficients. -/
abbrev image (m : ℕ) (B : Matrix ι ι ℤ) :=
  LinearMap.range ((reduce m).comp B.mulVecLin)

/-- A cofactor prime to p acts bijectively on the p-primary subgroup. -/
theorem cofactor_bijective {G : Type*} [AddCommGroup G] [Finite G] {d : ℕ} (hd : ¬p ∣ d) :
    Function.Bijective (fun z : pPrimary p G => d • z) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  change d • x = d • y at h
  have haz : d • (x-y).val = 0 := by
    exact congrArg Subtype.val (show d • (x-y) = 0 by rw [smul_sub,h,sub_self])
  obtain ⟨k,hk⟩ := (mem_primary_iff_order (x-y).val).mp (x-y).property
  have hdiv : p^k ∣ d := hk ▸ addOrderOf_dvd_of_nsmul_eq_zero haz
  have hk0 : k=0 := by
    exact Classical.byContradiction fun hn => hd ((dvd_pow_self p hn).trans hdiv)
  rw [hk0,pow_zero] at hk
  have h1 : (1:ℕ) • (x-y).val = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hk)
  rw [one_smul] at h1
  exact sub_eq_zero.mp (Subtype.ext h1)

private theorem image_card_aux (A : Matrix ι ι ℤ) [Finite (MatrixCoker A)]
    (m n d : ℕ) (hd : ¬p ∣ d) (h : ∀ z : MatrixCoker A, (p^m*d) • z = 0) :
    Nat.card (Killed n (pPrimary p (MatrixCoker A))) *
    Nat.card (LinearMap.range ((n*d) • (LinearMap.range A.mulVecLin).mkQ)) =
    Nat.card (pPrimary p (MatrixCoker A)) := by
  let P := pPrimary p (MatrixCoker A)
  let F := n • P.subtype
  have he : F.range = (LinearMap.range ((n*d) •
      (LinearMap.range A.mulVecLin).mkQ)).toAddSubgroup := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := (cofactor_bijective (G:=MatrixCoker A) hd).surjective x
      obtain ⟨v,hv⟩ := (LinearMap.range A.mulVecLin).mkQ_surjective y.val
      refine ⟨v,?_⟩
      change (n*d) • (LinearMap.range A.mulVecLin).mkQ v = n • x.val
      rw [hv,mul_smul]
      exact congrArg (fun u : P => n • u.val) hy
    · rintro ⟨v,rfl⟩
      let z := (LinearMap.range A.mulVecLin).mkQ v
      have hz : d • z ∈ P := ⟨m,by rw [←mul_smul]; exact h z⟩
      exact ⟨⟨d • z,hz⟩,(mul_smul n d z).symm⟩
  have hc := F.ker.card_mul_index
  rw [AddSubgroup.index_ker,he] at hc
  have hker : Nat.card (Killed n P) = Nat.card F.ker := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    change n • x = 0 ↔ n • x.val = 0
    exact ⟨fun hx => congrArg Subtype.val hx, fun hx => Subtype.ext hx⟩
  rw [hker]
  exact hc

/-- For A B = p³ d I, reduction of B modulo p or p² measures respectively
the images of multiplication by p² or p on the actual primary group. -/
theorem image_card (A B : Matrix ι ι ℤ) [Finite (MatrixCoker A)] {d : ℕ}
    (hd : ¬p ∣ d) (hinj : Function.Injective A.mulVecLin)
    (hAB : A*B = (p^3*d) • 1) (k : ℕ) (hk : k ≤ 3) :
    Nat.card (Killed (p^(3-k)) (pPrimary p (MatrixCoker A))) *
    Nat.card (image (p^k) B) = Nat.card (pPrimary p (MatrixCoker A)) := by
  have h₀ : d ≠ 0 := fun e => hd (e.symm ▸ dvd_zero _)
  have e : A*B = (p^k*(p^(3-k)*d)) • 1 := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hk,hAB]
  let E := layerEquiv A B (p^k) (p^(3-k)*d) (pow_ne_zero k hp.out.ne_zero)
    (mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) h₀) hinj e
  rw [←Nat.card_congr E.toEquiv]
  exact image_card_aux A 3 _ d hd ((coker_annihilator_iff A _).mpr ⟨B,hAB⟩)

/-- A pair of integral image counts and the total p-part suffice for an
actual additive equivalence. No transfer of a rational eigenbasis is assumed. -/
theorem classify (A B : Matrix ι ι ℤ) [Finite (MatrixCoker A)] {d : ℕ}
    (hd : ¬p ∣ d) (hinj : Function.Injective A.mulVecLin)
    (hAB : A*B = (p^3*d) • 1) (a b c : ℕ)
    (h₁ : Nat.card (image p B) = p^c)
    (h₂ : Nat.card (image (p^2) B) = p^(b+2*c))
    (hsize : Nat.card (pPrimary p (MatrixCoker A)) = p^(a+2*b+3*c)) :
    Nonempty (pPrimary p (MatrixCoker A) ≃+ Layers p a b c) := by
  let G := pPrimary p (MatrixCoker A)
  have hann : ∀ x : G, p^3 • x = 0 :=
    (primary_annihilator_iff_matrix A _).mpr ⟨d,hd,B,hAB⟩
  have one := image_card A B hd hinj hAB 1 (by decide)
  have two := image_card A B hd hinj hAB 2 (by decide)
  rw [pow_one,h₁,hsize] at one
  rw [h₂,hsize] at two
  apply (layers_iff_counts G hann a b c).mpr
  refine ⟨?_,?_,?_⟩
  · apply Nat.mul_right_cancel (pow_pos hp.out.pos (b+2*c))
    rw [←pow_add,show a+b+c+(b+2*c) = a+2*b+3*c by omega]
    exact two
  · apply Nat.mul_right_cancel (pow_pos hp.out.pos c)
    rw [←pow_add,show a+2*b+2*c+c = a+2*b+3*c by omega]
    exact one
  · let e : Killed (p^3) G ≃ G :=
      ⟨Subtype.val,fun x => ⟨x,hann x⟩,fun _ => rfl,fun _ => rfl⟩
    exact (Nat.card_congr e).trans hsize

end Heisenberg.IntegralLayers
