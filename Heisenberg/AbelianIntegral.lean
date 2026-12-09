import Heisenberg.AbelianRank
import Heisenberg.AbelianMiddle

namespace Heisenberg.AbelianPairing

open Matrix InversePairing GreenLayer

variable {p : ℕ} [hp' : Fact p.Prime] {K : Type*} [Field K] [CharZero K]

abbrev Pinned (p : ℕ) [Fact p.Prime] := Lattice.Away (0 : Plane p)

private def delta (v : Plane p) (j : Pinned p) : ℤ := if v=j.val then 1 else 0

/-- The reduced triangular-lattice Laplacian on the quotient by the center. -/
def planeMatrix (p : ℕ) [Fact p.Prime] : Matrix (Pinned p) (Pinned p) ℤ :=
  fun i j =>
    let x := i.val.1
    let y := i.val.2
    6*delta (x,y) j - (delta (x+1,y) j + delta (x,y+1) j + delta (x+1,y+1) j +
      delta (x-1,y) j + delta (x,y-1) j + delta (x-1,y-1) j)

def restrictPlane (q : ZMod p → ZMod p → K) (i : Pinned p) := q i.val.1 i.val.2

def planeCoord (w : Div p) := Lattice.divisorCoords (0:Plane p) w

private def basisDiv (j : Pinned p) : Div p :=
  (Lattice.divisorCoords (0:Plane p)).symm (Pi.single j 1)

private theorem coord_basis (j : Pinned p) : planeCoord (basisDiv j) = Pi.single j 1 :=
  LinearEquiv.apply_symm_apply _ _

omit [CharZero K] in
private theorem delta_action (q : ZMod p → ZMod p → K) (h0 : q 0 0=0) (v : Plane p) :
    (∑ j : Pinned p, (delta v j : K) * restrictPlane q j) = q v.1 v.2 := by
  by_cases h : v=0
  · subst v
    change (∑ j : Pinned p, (delta 0 j:K) * restrictPlane q j) = q 0 0
    rw [h0]
    apply Finset.sum_eq_zero
    intro j _
    simp [delta,j.property.symm]
  let i : Pinned p := ⟨v,h⟩
  rw [Finset.sum_eq_single i]
  · simp [delta,restrictPlane,i]
  · intro j _ hji
    have hn : v≠j.val := fun he => hji (Subtype.ext he.symm)
    simp [delta,hn]
  · simp

omit [CharZero K] in
theorem plane_action (q : ZMod p → ZMod p → K) (h0 : q 0 0=0) :
    ((planeMatrix p).map (Int.castRingHom K)).mulVec (restrictPlane q) =
      restrictPlane (baseLap q) := by
  funext i
  simp only [mulVec,dotProduct,Matrix.map_apply,Int.coe_castRingHom,planeMatrix,Int.cast_sub,
    Int.cast_add,Int.cast_mul,Int.cast_ofNat,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,delta_action q h0]
  rfl

/-- The matrix whose columns are the actual pinned potentials. -/
noncomputable def planeInverse (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    Matrix (Pinned p) (Pinned p) K :=
  fun i j => restrictPlane (basePotential (values (basisDiv j))) i

omit [CharZero K] in
private theorem restrict_basis (j : Pinned p) :
    restrictPlane (values (K:=K) (basisDiv j)) = Pi.single j 1 := by
  funext i
  change ((planeCoord (basisDiv j) i : ℤ):K) = _
  rw [coord_basis]
  simp [Pi.single_apply,apply_ite]

theorem plane_inverse_right (hp : 5≤p) :
    (planeMatrix p).map (Int.castRingHom K) * planeInverse p K = 1 := by
  ext i j
  obtain ⟨h0,hs⟩ := abelian_inverse_spec hp (values (K:=K) (basisDiv j)) (values_sum _)
  change ((planeMatrix p).map (Int.castRingHom K)).mulVec
      (restrictPlane (basePotential (values (basisDiv j)))) i = _
  rw [plane_action _ h0,hs,restrict_basis]
  simp [Pi.single_apply,Matrix.one_apply]

theorem plane_inverse_left (hp : 5≤p) :
    planeInverse p K * (planeMatrix p).map (Int.castRingHom K) = 1 :=
  Matrix.mul_eq_one_comm.mp (plane_inverse_right hp)

omit [CharZero K] in
private theorem pinned_pair (v : Div p) (q : ZMod p → ZMod p → K) (h : q 0 0=0) :
    (∑ x, ∑ y, values v x y * q x y) =
    restrictPlane (values v) ⬝ᵥ restrictPlane q := by
  let f (z : Plane p) := values v z.1 z.2*q z.1 z.2
  have he := (Equiv.optionSubtypeNe (0:Plane p)).sum_comp f
  rw [Fintype.sum_option] at he
  simpa [f,h,Fintype.sum_prod_type,restrictPlane,dotProduct] using he.symm

theorem inverse_coords_formula (hp : 5≤p) (v w : Div p) :
    basePairing (values (K:=K) v) (values w) =
      restrictPlane (values v) ⬝ᵥ (planeInverse p K *ᵥ restrictPlane (values w)) := by
  obtain ⟨h0,hs⟩ := abelian_inverse_spec hp (values (K:=K) w) (values_sum _)
  have he := plane_action _ h0
  rw [hs] at he
  rw [basePairing,pinned_pair v _ h0]
  congr 1
  rw [←he,mulVec_mulVec,plane_inverse_left hp,one_mulVec]

theorem inverse_basis (hp : 5≤p) (i j : Pinned p) :
    basePairing (values (K:=K) (basisDiv i)) (values (basisDiv j)) = planeInverse p K i j := by
  rw [inverse_coords_formula hp,restrict_basis,restrict_basis,mulVec_single_one,single_one_dotProduct,transpose_apply]

theorem inverse_symmetric (hp : 5≤p) : (planeInverse p K).transpose=planeInverse p K := by
  ext i j
  have hj := (abelian_inverse_spec hp (values (K:=K) (basisDiv j)) (values_sum _)).2
  have hi := (abelian_inverse_spec hp (values (K:=K) (basisDiv i)) (values_sum _)).2
  have he := base_symmetric hp (basePotential (values (K:=K) (basisDiv j)))
    (basePotential (values (basisDiv i)))
  rw [hj,hi] at he
  rw [transpose_apply,←inverse_basis hp,←inverse_basis hp]
  simpa only [basePairing,mul_comm] using he

/-- Simultaneously clear all p-unit denominators of the scaled abelian inverse,
retaining both matrix identities over the integers and the original pairing. -/
theorem plane_integral_matrix (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) :
    ∃ (n : ℤ) (B : Matrix (Pinned p) (Pinned p) ℤ), (n:ZMod p)≠0 ∧ B.transpose=B ∧
      planeMatrix p * B = ((p:ℤ)^2*n) • (1:Matrix (Pinned p) (Pinned p) ℤ) ∧
      B * planeMatrix p = ((p:ℤ)^2*n) • (1:Matrix (Pinned p) (Pinned p) ℤ) ∧
      ∀ v w : Div p, (n:K) * scaledBase K v w =
        ((planeCoord v ⬝ᵥ B.mulVecLin (planeCoord w) : ℤ) : K) := by
  let P := planeInverse p K
  have hi := (base_top_quotient hp ψ hψ).1
  let entries (i : Pinned p × Pinned p) := scaledBase K (basisDiv i.1) (basisDiv i.2)
  obtain ⟨n,hn,h⟩ := common_denominator (p:=p) entries (fun i => hi _ _)
  choose vals hvals using h
  let B : Matrix (Pinned p) (Pinned p) ℤ := fun i j => vals (i,j)
  let m := (n:K)*(p:K)^2
  have he (i j : Pinned p) : (B i j:K) = m * P i j := by
    simpa [B,m,P,entries,scaledBase,inverse_basis hp,mul_assoc] using (hvals (i,j)).symm
  let F : Matrix (Pinned p) (Pinned p) ℤ →+* Matrix (Pinned p) (Pinned p) K :=
    (Int.castRingHom K).mapMatrix
  have hF : Function.Injective F := by
    intro X Y hXY
    ext i j
    exact Int.cast_injective (α:=K) (congrFun (congrFun hXY i) j)
  have hB : F B = m • P := by ext i j; exact he i j
  have hI : F (((p:ℤ)^2*n) • (1:Matrix (Pinned p) (Pinned p) ℤ)) =
      m • (1:Matrix (Pinned p) (Pinned p) K) := by
    ext i j
    change (((((p:ℤ)^2*n) • (1:Matrix (Pinned p) (Pinned p) ℤ)) i j : ℤ):K) = _
    by_cases hij : i=j <;> simp [m,Matrix.one_apply,hij,mul_comm]
  refine ⟨n,B,hn,?_,?_,?_,?_⟩
  · ext i j
    apply Int.cast_injective (α:=K)
    rw [transpose_apply,he,he,show P j i=P i j from congrFun (congrFun (inverse_symmetric hp) i) j]
  · apply hF
    rw [map_mul,hB,Matrix.mul_smul,show F (planeMatrix p)*P=1 from plane_inverse_right hp,hI]
  · apply hF
    rw [map_mul,hB,Matrix.smul_mul,show P*F (planeMatrix p)=1 from plane_inverse_left hp,hI]
  intro v w
  rw [scaledBase,inverse_coords_formula hp]
  change (n:K)*((p:K)^2 * (restrictPlane (values v) ⬝ᵥ (P *ᵥ restrictPlane (values w)))) = _
  rw [←mul_assoc]
  change m * _ = _
  rw [← smul_eq_mul,←dotProduct_smul,←smul_mulVec_assoc,←hB]
  simp [F,mulVecLin_apply,mulVec,dotProduct,restrictPlane,values,planeCoord,Lattice.divisorCoords]

private theorem divisible_iff_reduces {x : K} (n b : ℤ) (hn : (n:ZMod p)≠0)
    (h : (n:K)*x=(b:K)) : Reduces x (0 : ZMod p) ↔ (b:ZMod p)=0 := by
  constructor
  · intro hr
    have h' : Reduces x ((b:ZMod p)/(n:ZMod p)) := ⟨n,b,hn,h,mul_div_cancel₀ _ hn⟩
    exact (div_eq_zero_iff.mp (h'.unique hr)).resolve_right hn
  · intro hb
    exact ⟨n,b,hn,h,by rw [hb,mul_zero]⟩

/-- On the top radical, the p-scaled inverse pairing has radical exactly
p times the integral divisor lattice plus the image of the integer Laplacian.
This is a statement about the original abelian graph and the actual inverse. -/
theorem base_middle_radical (hp : 5≤p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (w : Div p) (hw : TopNull K w) :
    (∀ v : Div p, TopNull K v →
      Reduces ((p:K) * basePairing (values v) (values w)) (0:ZMod p)) ↔
    ∃ u t : Pinned p → ℤ, planeCoord w=(planeMatrix p).mulVecLin u + (p:ℤ) • t := by
  obtain ⟨n,B,hn,hs,hAB,hBA,h⟩ := plane_integral_matrix hp ψ hψ
  have h0 (v : Div p) : TopNull K v ↔ reduce p (B.mulVecLin (planeCoord v))=0 := by
    constructor
    · intro hv
      funext i
      have ho := (divisible_iff_reduces _ _ hn (h (basisDiv i) v)).mp (hv (basisDiv i))
      rw [coord_basis,single_one_dotProduct] at ho
      exact ho
    · intro hv u
      apply (divisible_iff_reduces _ _ hn (h u v)).mpr
      rw [reduce_dot,hv,dotProduct_zero]
  obtain ⟨y,hy⟩ := (reduce_zero _).mp ((h0 w).mp hw)
  have h1 (v : Div p) : Reduces ((p:K) * basePairing (values v) (values w)) (0:ZMod p) ↔
      ((planeCoord v ⬝ᵥ y : ℤ):ZMod p)=0 := by
    apply divisible_iff_reduces n _ hn
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp'.out.ne_zero : (p:K)≠0)
    have hh := h v w
    rw [hy,dotProduct_smul,smul_eq_mul,Int.cast_mul,Int.cast_natCast,scaledBase] at hh
    rw [←hh]
    ring
  rw [←matrix_range_lift (p:=p),←integral_middle_radical _ _ _ hn hs hAB hBA _ _ hy]
  simp_rw [h0,h1]
  constructor
  · intro hf x
    obtain ⟨u,hu⟩ := (Lattice.divisorCoords (0:Plane p)).surjective x
    rw [←hu]
    exact hf u
  · exact fun hf v => hf _

end Heisenberg.AbelianPairing
