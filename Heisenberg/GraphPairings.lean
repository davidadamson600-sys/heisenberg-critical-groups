import Heisenberg.MiddleLayer
import Heisenberg.AbelianRank
import Heisenberg.AbelianResidue
import Heisenberg.Kirchhoff

/-!
Pass from the characteristic-zero inverse formula to the integral image
counts. The only input to the top-layer argument concerning the nonlinear
term is its p-integrality on integral degree-zero divisors.
-/

namespace Heisenberg.GraphPairings

open InversePairing AbelianPairing GreenLayer Matrix

variable {p : ℕ} [hp' : Fact p.Prime] {K : Type*} [Field K] [CharZero K]

abbrev Source (p : ℕ) := NonRoot p → ℤ

def spread (v : Source p) := Lattice.balance (origin p) v

theorem spread_sum (v : Source p) : ∑ i, spread v i = 0 :=
  ((Lattice.divisorCoords (origin p)).symm v).property

def projectIntegral (p : ℕ) [Fact p.Prime] : Source p →ₗ[ℤ] AbelianPairing.Div p where
  toFun v := ⟨fun q => ∑ z, spread v (q.1,q.2,z), by
    change (∑ q : Plane p, ∑ z, spread v (q.1,q.2,z)) = 0
    have h := spread_sum v
    simp only [Fintype.sum_prod_type] at h ⊢
    exact h⟩
  map_add' v w := by
    have h : spread (v+w) = spread v + spread w :=
      congrArg Subtype.val ((Lattice.divisorCoords (origin p)).symm.map_add v w)
    apply Subtype.ext
    funext q
    exact (congrArg (fun f : Vertex p → ℤ => ∑ z, f (q.1,q.2,z)) h).trans Finset.sum_add_distrib
  map_smul' n v := by
    have h : spread (n • v) = n • spread v :=
      congrArg Subtype.val ((Lattice.divisorCoords (origin p)).symm.map_smul n v)
    apply Subtype.ext
    funext q
    change (∑ z, spread (n • v) (q.1,q.2,z)) = n • (∑ z, spread v (q.1,q.2,z))
    rw [h,Finset.smul_sum]
    rfl

theorem project_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (projectIntegral p) := by
  intro w
  let u : Lattice.DivZero (Vertex p) := ⟨fun v => if v.2.2=0 then w.val (v.1,v.2.1) else 0, by
    have hw : ∑ q, w.val q=0 := w.property
    rw [Fintype.sum_prod_type] at hw
    change (∑ v : Vertex p, if v.2.2=0 then w.val (v.1,v.2.1) else 0) = 0
    simpa [Fintype.sum_prod_type] using hw⟩
  let x := Lattice.divisorCoords (origin p) u
  have hx : spread x=u.val :=
    congrArg Subtype.val ((Lattice.divisorCoords (origin p)).symm_apply_apply u)
  refine ⟨x,Subtype.ext ?_⟩
  funext q
  change (∑ z, spread x (q.1,q.2,z)) = w.val q
  rw [hx]
  simp [u]

def castDiv (K : Type*) [Field K] (x : Source p) (i : Vertex p) : K := (spread x i : K)

theorem cast_sum (x : Source p) : ∑ i, castDiv K x i = 0 := by
  simpa [castDiv] using congrArg (Int.castRingHom K) (spread_sum x)

theorem cast_project (x : Source p) : project (castDiv K x) = values (projectIntegral p x) := by
  funext i j
  change (∑ z, (spread x (i,j,z) : K)) = ((∑ z, spread x (i,j,z) : ℤ) : K)
  rw [Int.cast_sum]

noncomputable def centralTerm (hp : 5≤p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (x y : Source p) : K :=
  ∑ i, ∑ u, ∑ s : {s : ZMod p // s ≠ 0}, raw ψ (castDiv K x) u s.val i *
    solveBlock hp t ψ hψ (-u) (-s.val) (neg_ne_zero.mpr s.property)
      (raw ψ (castDiv K y) (-u) (-s.val)) i

/-- Integrality of the explicit nonlinear character sum in the inverse formula. -/
def CentralIntegral (hp : 5≤p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0) : Prop :=
  ∀ x y : Source p, ∃ r : ZMod p, Reduces (centralTerm hp t ψ hψ x y) r

noncomputable def top (K : Type*) [Field K] (t : ZMod p) (x y : Source p) : K :=
  (p:K)^3 * pairing t (castDiv K x) (castDiv K y)

/-- After multiplication by p³ the nonlinear contribution is killed in the
residue field. The statement records both integrality and the residue. -/
theorem top_reduction (hp : 5≤p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (hi : CentralIntegral hp t ψ hψ) (x y : Source p) (r : ZMod p) :
    Reduces (top K t x y) r ↔
      Reduces (scaledBase K (projectIntegral p x) (projectIntegral p y)) r := by
  obtain ⟨u,hu⟩ := hi x y
  have he := inverse_formula hp t ψ hψ (castDiv K x) (castDiv K y) (cast_sum x) (cast_sum y)
  rw [cast_project,cast_project] at he
  have eq : top K t x y = scaledBase K (projectIntegral p x) (projectIntegral p y) +
      (p:K) * centralTerm hp t ψ hψ x y := by
    unfold top scaledBase centralTerm
    linear_combination (p:K)*he
  have h₀ : Reduces ((p:K)*centralTerm hp t ψ hψ x y) (0:ZMod p) := by
    simpa using (Reduces.int (K:=K) (p:=p) (p:ℤ)).mul hu
  rw [eq]
  constructor
  · intro h
    simpa only [add_neg_cancel_right,neg_zero,add_zero] using h.add h₀.neg
  · intro h
    simpa only [add_zero] using h.add h₀

private theorem top_matrix (t : ZMod p) (x y : Source p) :
    top K t x y = (p:K)^3 *
      dotProduct (fun i => (x i:K)) ((reduced t)⁻¹.mulVec (fun i => (y i:K))) := by
  unfold top pairing
  rw [←(Equiv.optionSubtypeNe (origin p)).sum_comp,Fintype.sum_option]
  have hn (i : NonRoot p) : i.val ≠ origin p := i.property
  simp [potential,InversePairing.pin,castDiv,spread,hn,dotProduct]

private theorem top_entry (t : ZMod p) (i j : NonRoot p) :
    top K t (Pi.single i 1) (Pi.single j 1) = (p:K)^3 * (reduced t)⁻¹ i j := by
  rw [top_matrix]
  have hs (a : NonRoot p) :
      (fun x => (((Pi.single a (1:ℤ) : NonRoot p → ℤ) x):K)) = (Pi.single a 1 : NonRoot p → K) := by
    funext x
    simp [Pi.single_apply]
  rw [hs,hs,single_one_dotProduct]
  simp [Matrix.mulVec]

/-- One cofactor works simultaneously for all source and test divisors. -/
theorem clear_inverse (hp : 5≤p) (t : ZMod p)
    (hint : ∀ x y : Source p, ∃ r : ZMod p, Reduces (top K t x y) r) :
    ∃ (d : ℕ) (B : Matrix (NonRoot p) (NonRoot p) ℤ), ¬p ∣ d ∧
      reducedLaplacian p t * B = (p^3*d) • 1 ∧
      ∀ x y : Source p, (d:K)*top K t x y = ((dotProduct x (B.mulVec y) : ℤ):K) := by
  let X : NonRoot p × NonRoot p → K := fun q => (p:K)^3 * (reduced t)⁻¹ q.1 q.2
  have hx (i : NonRoot p × NonRoot p) : ∃ r : ZMod p, Reduces (X i) r := by
    dsimp only [X]
    rw [←top_entry]
    exact hint _ _
  obtain ⟨n,hn,he⟩ := common_denominator X hx
  choose c hc using he
  let d := n.natAbs^2
  let B : Matrix (NonRoot p) (NonRoot p) ℤ := fun i j => n*c (i,j)
  have hd : (d:ℤ) = n^2 := by simp [d,Int.natAbs_sq]
  have hdK : (d:K) = (n:K)^2 := by exact_mod_cast hd
  have hdp : (d:ZMod p) = (n:ZMod p)^2 := by
    simpa using congrArg (Int.castRingHom (ZMod p)) hd
  have hd' : ¬p ∣ d := by
    rw [←ZMod.natCast_zmod_eq_zero_iff_dvd,hdp]
    exact pow_ne_zero 2 hn
  let f := Int.castRingHom K
  have hB : f.mapMatrix B = ((d:K)*(p:K)^3) • (reduced t)⁻¹ := by
    ext i j
    change ((n*c (i,j):ℤ):K) = (d:K)*(p:K)^3*(reduced t)⁻¹ i j
    rw [Int.cast_mul,←hc,hdK]
    dsimp only [X]
    ring
  refine ⟨d,B,hd',?_,?_⟩
  · have hm : f.mapMatrix (reducedLaplacian p t * B) =
        f.mapMatrix ((p^3*d) • (1 : Matrix (NonRoot p) (NonRoot p) ℤ)) := by
      rw [map_mul,hB,Matrix.mul_smul,show f.mapMatrix (reducedLaplacian p t) = reduced t from rfl,
        Matrix.mul_nonsing_inv _ (reduced_unit hp t),map_nsmul,map_one]
      ext i j
      simp [nsmul_eq_mul,mul_assoc,mul_comm,mul_left_comm]
    ext i j
    exact Int.cast_injective (α:=K) (congrFun (congrFun hm i) j)
  · intro x y
    rw [top_matrix]
    have hentry (i j : NonRoot p) : (B i j:K) = (d:K)*(p:K)^3*(reduced t)⁻¹ i j :=
      congrFun (congrFun hB i) j
    simp only [dotProduct,Matrix.mulVec,Int.cast_sum,Int.cast_mul,hentry,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem scaled_zero {d : ℕ} (hd : ¬p ∣ d) {x : K} {c : ℤ} (hx : (d:K)*x=(c:K)) :
    Reduces x (0:ZMod p) ↔ (c:ZMod p)=0 := by
  have hn : (d:ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    have e := (Reduces.int (K:=K) (p:=p) (d:ℤ)).mul h
    rw [Int.cast_natCast,hx,mul_zero] at e
    exact (Reduces.int (K:=K) (p:=p) c).unique e
  · intro h
    exact ⟨d,c,by simpa using hn,by simpa using hx,by rw [mul_zero,h]⟩

theorem zero_column (w : Source p) :
    (∀ x : Source p, ((dotProduct x w : ℤ) : ZMod p) = 0) ↔
    reduce p w = 0 := by
  constructor
  · intro h
    funext i
    simpa [reduce] using h (Pi.single i 1)
  · intro h x
    have e : ∀ i, (w i:ZMod p)=0 := fun i => congrFun h i
    simp [dotProduct,e]

/-- The actual image of the cofactor-cleared inverse modulo p has the same
cardinality as the abelian moment quotient. -/
theorem top_image (hp : 5≤p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (hi : CentralIntegral hp t ψ hψ) (B : Matrix (NonRoot p) (NonRoot p) ℤ)
    {d : ℕ} (hd : ¬p ∣ d)
    (hB : ∀ x y : Source p, (d:K)*top K t x y = ((dotProduct x (B.mulVec y):ℤ):K)) :
    Nat.card (IntegralLayers.image p B) = p^(m₃ p) := by
  obtain ⟨_,N,hr,_,⟨e⟩⟩ := base_top_quotient hp ψ hψ
  let f := (reduce p).comp B.mulVecLin
  let g := N.mkQ.comp (projectIntegral p)
  have hg : Function.Surjective g := N.mkQ_surjective.comp (project_surjective p)
  have hk : LinearMap.ker f = LinearMap.ker g := by
    ext y
    change reduce p (B.mulVec y) = 0 ↔ N.mkQ (projectIntegral p y)=0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,hr,←zero_column]
    constructor
    · intro h v
      obtain ⟨x,rfl⟩ := project_surjective p v
      apply (top_reduction hp t ψ hψ hi x y 0).mp
      apply (scaled_zero hd (hB x y)).mpr
      exact h x
    · intro h x
      exact (scaled_zero hd (hB x y)).mp
        ((top_reduction hp t ψ hψ hi x y 0).mpr (h (projectIntegral p x)))
  let E := f.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (g.quotKerEquivOfSurjective hg))
  rw [Nat.card_congr E.toEquiv,Nat.card_congr e.toEquiv,Nat.card_fun]
  simp

/-- B inherits symmetry integrally, even when the chosen cofactor is not 1. -/
theorem inverse_symmetric (hp : 5≤p) (t : ZMod p)
    (B : Matrix (NonRoot p) (NonRoot p) ℤ) (n : ℕ)
    (h : reducedLaplacian p t * B = n • 1) : B.transpose=B := by
  have e := congrArg Matrix.transpose
    (GreenLayer.reverse_certificate _ _ _ (reduced_injective hp t) h)
  rw [Matrix.transpose_mul,reduced_symm,Matrix.transpose_smul,Matrix.transpose_one,←h] at e
  ext i j
  have hcol : (reducedLaplacian p t).mulVecLin (fun k => B.transpose k j) =
      (reducedLaplacian p t).mulVecLin (fun k => B k j) :=
    funext fun k => congrFun (congrFun e k) j
  exact congrFun (reduced_injective hp t hcol) i

/-- The normalized central sum being p-integral is sufficient for the actual
exponent p³ and the proposed upper multiplicity at every prime. -/
theorem top_certificate (hp : 5≤p) (t : ZMod p) (ψ : AddChar (ZMod p) K) (hψ : ψ≠0)
    (hi : CentralIntegral hp t ψ hψ) :
    ∃ (d : ℕ) (B : Matrix (NonRoot p) (NonRoot p) ℤ), ¬p ∣ d ∧
      reducedLaplacian p t * B = (p^3*d) • 1 ∧ B.transpose=B ∧
      Nat.card (IntegralLayers.image p B) = p^(m₃ p) ∧
      AddMonoid.exponent (Primary p t) = p^3 := by
  letI := critical_finite hp t
  have hint (x y : Source p) : ∃ r : ZMod p, Reduces (top K t x y) r := by
    obtain ⟨r,hr⟩ := (base_top_quotient hp ψ hψ).1 (projectIntegral p x) (projectIntegral p y)
    exact ⟨r,(top_reduction hp t ψ hψ hi x y r).mpr hr⟩
  obtain ⟨d,B,hd,hAB,hB⟩ := clear_inverse hp t hint
  have htop := top_image hp t ψ hψ hi B hd hB
  refine ⟨d,B,hd,hAB,inverse_symmetric hp t B _ hAB,htop,?_⟩
  have hex : ∃ i j, ¬ (p:ℤ) ∣ B i j := by
    by_contra! hall
    have hz (i j) : (B i j:ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hall i j)
    have hzero : (reduce p).comp B.mulVecLin = 0 := by
      ext x i
      simp [reduce,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,hz]
    have hsmall : Nat.card (IntegralLayers.image p B) ≤ 1 := by
      unfold IntegralLayers.image
      rw [hzero,LinearMap.range_zero]
      exact le_of_eq Nat.card_unique
    rw [htop] at hsmall
    exact (not_lt_of_ge hsmall) (one_lt_pow₀ hp'.out.one_lt (m₃_pos p).ne')
  obtain ⟨i,j,hij⟩ := hex
  exact certificate_exponent _ _ (reduced_injective hp t) 3 d hd hAB i j hij

end Heisenberg.GraphPairings
