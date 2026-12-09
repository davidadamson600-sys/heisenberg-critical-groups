import Heisenberg.Ladder
import Heisenberg.Oscillator
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace Heisenberg.LadderPairing

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Algebra (ZMod p) k]

/-- Coefficient vector supported at a single ladder index. -/
def ray (j : ZMod p) (b : k) (i : ZMod p) : k := if i=j then b else 0

/-- Truncated raising operator. The last basis vector maps to zero. -/
def raise : Module.End k (ZMod p → k) where
  toFun f i := if i=0 then 0 else f (i-1)
  map_add' _ _ := by ext i; by_cases h : i=0 <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : i=0 <;> simp [h]

def lower (κ : k) : Module.End k (ZMod p → k) where
  toFun f i := κ * algebraMap (ZMod p) k (i+1) * f (i+1)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

omit [Algebra (ZMod p) k] in
theorem raise_ray (j : ZMod p) (b : k) :
    raise (ray j b) = ray (j+1) (if j+1=0 then 0 else b) := by
  funext i
  by_cases h : i=j+1
  · subst i; simp [raise,ray]
  · have he : i-1 ≠ j := fun ha => h (by linear_combination ha)
    simp [raise,ray,h,he]

theorem lower_ray (κ : k) (j : ZMod p) (b : k) :
    lower κ (ray j b) = ray (j-1) (κ * algebraMap (ZMod p) k j * b) := by
  funext i
  by_cases h : i=j-1
  · subst i; simp [lower,ray]
  · have he : i+1 ≠ j := fun ha => h (by linear_combination ha)
    simp [lower,ray,h,he]

def act (κ : k) (d : ℤ) : Module.End k (ZMod p → k) :=
  if 0 ≤ d then raise^d.toNat else (lower κ)^(-d).toNat

omit [Algebra (ZMod p) k] in
private theorem up_line (n : ℕ) (j : ZMod p) (b : k) :
    ∃ c, (raise^n : Module.End k (ZMod p → k)) (ray j b) = ray (j+(n:ZMod p)) c := by
  induction n with
  | zero => exact ⟨b,by simp⟩
  | succ n ih =>
    obtain ⟨c,h⟩ := ih
    rw [pow_succ',Module.End.mul_apply,h,raise_ray]
    exact ⟨if j+(n:ZMod p)+1=0 then 0 else c,by simp [add_assoc]⟩

private theorem down_line (κ : k) (n : ℕ) (j : ZMod p) (b : k) :
    ∃ c, (lower κ^n : Module.End k (ZMod p → k)) (ray j b) = ray (j-(n:ZMod p)) c := by
  induction n with
  | zero => exact ⟨b,by simp⟩
  | succ n ih =>
    obtain ⟨c,h⟩ := ih
    rw [pow_succ',Module.End.mul_apply,h,lower_ray]
    exact ⟨κ * algebraMap (ZMod p) k (j-(n:ZMod p)) * c,by simp [sub_sub]⟩

theorem acts_on_line (κ : k) (d : ℤ) (j : ZMod p) (b : k) :
    ∃ c, act κ d (ray j b) = ray (j+(d:ZMod p)) c := by
  by_cases hd : 0 ≤ d
  · simpa [act,hd,Int.toNat_of_nonneg hd] using up_line d.toNat j b
  · have hn : 0 ≤ -d := by omega
    have hc := congrArg (fun v : ℤ => (v:ZMod p)) (Int.toNat_of_nonneg hn)
    push_cast at hc
    simpa [act,hd,hc,sub_eq_add_neg] using down_line κ (-d).toNat j b

omit [Algebra (ZMod p) k] in
private theorem up_unit (n a : ℕ) (h : a+n<p) (b : k) :
    (raise^n : Module.End k (ZMod p → k)) (ray (a:ZMod p) b) = ray ((a+n:ℕ):ZMod p) b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih (by omega),raise_ray]
    have hn : (((a+n:ℕ):ZMod p)+1)≠0 := by
      change _ ≠ _
      have hcast : (((a+n+1:ℕ):ZMod p)) ≠ 0 := fun hz => Nat.not_dvd_of_pos_of_lt
        (by omega : 0<a+n+1) (by omega : a+n+1<p) ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz)
      simpa using hcast
    rw [if_neg hn]
    simp [add_assoc]

private theorem down_unit (κ : k) (hκ : κ ≠ 0) (n a : ℕ) (hn : n≤a) (ha : a<p) (b : k) (hb : b≠0) :
    ∃ c ≠ (0:k), (lower κ^n : Module.End k (ZMod p → k)) (ray (a:ZMod p) b) =
      ray ((a-n:ℕ):ZMod p) c := by
  induction n with
  | zero => exact ⟨b,hb,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih (by omega)
    rw [pow_succ',Module.End.mul_apply,he,lower_ray]
    have hcast : (((a-n:ℕ):ZMod p)) ≠ 0 := fun hz => Nat.not_dvd_of_pos_of_lt
      (by omega : 0<a-n) (by omega : a-n<p) ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    refine ⟨_,mul_ne_zero (mul_ne_zero hκ (by simpa only [map_zero] using (algebraMap (ZMod p) k).injective.ne hcast)) hc,?_⟩
    rw [show a-(n+1)=(a-n)-1 by omega,Nat.cast_sub (by omega : 1≤a-n),Nat.cast_one]

theorem between_units (κ : k) (hκ : κ≠0) (a b : ℕ) (ha : a<p) (hb : b<p) (v : k) (hv : v≠0) :
    ∃ c ≠ (0:k), act κ ((b:ℤ)-a) (ray (a:ZMod p) v) = ray (b:ZMod p) c := by
  by_cases hab : a≤b
  · have hpos : 0≤(b:ℤ)-a := by omega
    have hn : ((b:ℤ)-a).toNat=b-a := by omega
    simp only [act,if_pos hpos,hn]
    refine ⟨v,hv,?_⟩
    simpa [Nat.add_sub_of_le hab] using up_unit (b-a) a (by omega : a+(b-a)<p) v
  · have hneg : ¬0≤(b:ℤ)-a := by omega
    have hn : (-((b:ℤ)-a)).toNat=a-b := by omega
    simp only [act,if_neg hneg,hn]
    simpa [show a-(a-b)=b by omega] using down_unit κ hκ (a-b) a (by omega) ha v hv

/-- Central diagonal entry of the row operator times the column operator. -/
def entry (κ : k) (r c : ℤ) : k :=
  act κ (-r) (act κ c (ray (middle p) 1)) (middle p)

theorem off_diagonal (κ : k) (r c : ℤ) (h : (r:ZMod p)≠(c:ZMod p)) : entry (p:=p) κ r c = 0 := by
  unfold entry
  obtain ⟨v,hv⟩ := acts_on_line κ c (middle p) 1
  rw [hv]
  obtain ⟨w,hw⟩ := acts_on_line κ (-r) (middle p+(c:ZMod p)) v
  rw [hw]
  have he : middle p ≠ middle p+(c:ZMod p)+(-r:ℤ) := by
    push_cast
    intro hh
    exact h (by linear_combination hh)
  unfold ray
  rw [if_neg he]

theorem diagonal_nonzero (κ : k) (hκ : κ≠0) (d : ℤ)
    (lo : 0≤(p/2:ℕ)+d) (hi : (p/2:ℕ)+d < (p:ℤ)) : entry (p:=p) κ d d ≠ 0 := by
  let a := p/2
  let b := ((a:ℤ)+d).toNat
  have ha : a<p := by have hp := (Fact.out : p.Prime).pos; dsimp [a]; omega
  have hb : b<p := by dsimp [a,b]; omega
  have hd : d=(b:ℤ)-a := by dsimp [a,b]; omega
  have hr : -d=(a:ℤ)-b := by omega
  obtain ⟨u,hu,he⟩ := between_units κ hκ a b ha hb 1 one_ne_zero
  obtain ⟨v,hv,hr'⟩ := between_units κ hκ b a hb ha u hu
  unfold entry middle
  change act κ (-d) (act κ d (ray (a:ZMod p) 1)) (a:ZMod p) ≠ 0
  rw [hr,hd,he,hr']
  simpa [ray] using hv

/-- Projection onto the actual null coordinate of the diagonal oscillator. -/
def projector : Module.End k (ZMod p → k) where
  toFun f := ray (middle p) (f (middle p))
  map_add' f g := by ext i; by_cases h : i=middle p <;> simp [ray,h]
  map_smul' r f := by ext i; by_cases h : i=middle p <;> simp [ray,h]

theorem projector_range (hp : 5 ≤ p) (κ : k) (hκ : κ≠0) :
    LinearMap.range (projector (p:=p) (k:=k)) = LinearMap.ker (oscillator (p:=p) κ) := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    change (oscillator κ) (projector g) = 0
    funext i
    by_cases hi : i=middle p
    · simp [oscillator,projector,ray,hi,(oscillator_zero_iff hp hκ _).mpr rfl]
    · simp [oscillator,projector,ray,hi]
  · intro hf
    refine ⟨f,?_⟩
    funext i
    by_cases hi : i=middle p
    · simp [projector,ray,hi]
    · have hz : oscillatorValue κ i * f i = 0 := congrFun hf i
      have hv := (mul_eq_zero.mp hz).resolve_left (fun he => hi ((oscillator_zero_iff hp hκ i).mp he))
      simp [projector,ray,hi,hv]

omit [Algebra (ZMod p) k] in
theorem trace_projector (U : Module.End k (ZMod p → k)) :
    Matrix.trace (LinearMap.toMatrix' (U * projector)) = U (ray (middle p) 1) (middle p) := by
  rw [Matrix.trace]
  change (∑ i, (LinearMap.toMatrix' (U * projector)) i i) = _
  simp_rw [LinearMap.toMatrix'_apply]
  rw [Finset.sum_eq_single (middle p)]
  · simp [projector,ray]
  · intro i _ hi
    change U (ray (middle p) (if middle p=i then 1 else 0)) i=0
    rw [if_neg (Ne.symm hi)]
    have hz : ray (middle p) (0:k)=0 := by funext j; simp [ray]
    rw [hz,map_zero]; rfl
  · simp

theorem trace_entry (κ : k) (r c : ℤ) :
    Matrix.trace (LinearMap.toMatrix' (act (p:=p) κ (-r) * act κ c * projector)) =
      entry (p:=p) κ r c := trace_projector _

abbrev Labels (l : ℕ) := Fin (l+1) × Fin (l+1)

def weight {l : ℕ} (j : Labels l) := j.1.val+j.2.val
def offset {l : ℕ} (j : Labels l) : ℤ := (j.1.val:ℤ)-j.2.val

private theorem bounds {l : ℕ} (j : Labels l) : -(l:ℤ) ≤ offset j ∧ offset j ≤ (l:ℤ) := by
  have h₁ := j.1.isLt
  have h₂ := j.2.isLt
  dsimp [offset]
  omega

private theorem distinguish {l : ℕ} (h : 2*l < p) {i j : Labels l} (hw : weight i=weight j)
    (hne : i≠j) : (offset i : ZMod p) ≠ (offset j : ZMod p) := by
  intro he
  have hz : (((offset i-offset j:ℤ):ZMod p)) = 0 := by push_cast; rw [he,sub_self]
  have hdvd := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  have hi := bounds i
  have hj := bounds j
  have ht : (offset i - offset j).natAbs < p := by omega
  have hd := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd ht)
  apply hne
  dsimp [offset,weight] at hw hd
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- Entries of total weight less than 2l may be arbitrary. Entries on the
weight boundary are the actual central matrix coefficients of the ladder
operators, scaled by γ. Larger total weights vanish. -/
def minor {l : ℕ} (κ γ : k) (filler : Matrix (Labels l) (Labels l) k) :
    Matrix (Labels l) (Labels l) k := fun i j =>
  if weight i < weight j then 0 else if weight i = weight j then γ*entry (p:=p) κ (offset i) (offset j)
  else filler i j

theorem minor_injective (hp : 5 ≤ p) {l : ℕ} (hl : l ≤ (p-1)/2) (κ γ : k)
    (hκ : κ≠0) (hγ : γ≠0) (filler : Matrix (Labels l) (Labels l) k) :
    Function.Injective (minor (p:=p) κ γ filler).mulVecLin := by
  apply weighted_minor_injective weight
  · intro i j ht hij
    rcases lt_or_eq_of_le ht with h|h
    · simp [minor,h]
    · rw [minor,if_neg (by omega),if_pos h,off_diagonal κ _ _
        (distinguish (p:=p) (by omega) h hij),mul_zero]
  · intro i
    have hi := bounds i
    simp only [minor,lt_self_iff_false,if_false,if_true]
    exact mul_ne_zero hγ (diagonal_nonzero κ hκ _ (by omega) (by omega))

/-- A realization of this antidiagonal minor has rank at least (l+1)². -/
theorem pairing_rank (hp : 5 ≤ p) {l : ℕ} (hl : l ≤ (p-1)/2) (κ γ : k)
    (hκ : κ≠0) (hγ : γ≠0) (filler : Matrix (Labels l) (Labels l) k)
    {V T : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup T] [Module k T] (F : V →ₗ[k] T) (P : (Labels l → k) →ₗ[k] V)
    (Q : T →ₗ[k] (Labels l → k))
    (h : (Q.comp F).comp P = (minor (p:=p) κ γ filler).mulVecLin) :
    (l+1)^2 ≤ Module.finrank k (LinearMap.range F) := by
  have hi : Function.Injective ((Q.comp F).comp P) := h ▸ minor_injective hp hl κ γ hκ hγ filler
  simpa [Labels,pow_two] using rank_from_minor F P Q hi

/-- On coefficient vectors, W is truncated multiplication by the variable,
and D is differentiation. Their commutator, including the last basis vector,
is the identity in characteristic p. -/
theorem derivative_variable :
    lower (p:=p) (1:k) * raise - raise * lower (p:=p) (1:k) = 1 := by
  apply LinearMap.ext
  intro f
  funext i
  change 1*(algebraMap (ZMod p) k (i+1))*(if i+1=0 then 0 else f (i+1-1)) -
    (if i=0 then 0 else 1*algebraMap (ZMod p) k (i-1+1)*f (i-1+1)) = f i
  by_cases hi : i=0
  · subst i; simp
  · by_cases hj : i+1=0
    · have hc : algebraMap (ZMod p) k i+1=0 := by
        simpa using congrArg (algebraMap (ZMod p) k) hj
      simp [hi,hj]; linear_combination -(f i)*hc
    · simp [hi,hj,add_mul]

/-- Coefficients of the truncated Gaussian lying in the kernel of D−sW. -/
def gauss (s : k) : ℕ → k
  | 0 => 1
  | 1 => 0
  | n+2 => s * gauss s n / (n+2:k)

private theorem gauss_odd (s : k) (n : ℕ) : gauss s (2*n+1)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,gauss,ih]
    simp

private theorem gauss_step (s : k) (n : ℕ) (hn : n+2<p) :
    (n+2:k)*gauss s (n+2)=s*gauss s n := by
  have hcast : (((n+2:ℕ):ZMod p)) ≠ 0 := fun hz => Nat.not_dvd_of_pos_of_lt
    (by omega : 0<n+2) hn ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  have hne : (n+2:k) ≠ 0 := by
    have h := (algebraMap (ZMod p) k).injective.ne hcast
    rw [map_natCast,map_zero] at h
    exact_mod_cast h
  rw [gauss]
  field_simp

def gaussian (s : k) (i : ZMod p) : k := gauss s i.val

omit [Fact p.Prime] [Algebra (ZMod p) k] in
theorem gaussian_ne_zero (s : k) : gaussian (p:=p) s ≠ 0 := by
  intro h
  have hh := congrFun h 0
  simp [gaussian,gauss] at hh

theorem gaussian_equation (hp : 5 ≤ p) (s : k) :
    lower (p:=p) (1:k) (gaussian s) = s • raise (gaussian (p:=p) s) := by
  funext i
  let a := i.val
  have ha : a<p := i.val_lt
  have he : (a:ZMod p)=i := ZMod.natCast_zmod_val i
  rw [←he]
  change 1*algebraMap (ZMod p) k ((a:ZMod p)+1)*gauss s ((a:ZMod p)+1).val =
    s*(if (a:ZMod p)=0 then 0 else gauss s ((a:ZMod p)-1).val)
  generalize a = b at ha ⊢
  cases b with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,map_one,if_true,mul_zero]
    rw [show (1 : ZMod p).val=1 from ZMod.val_one p]
    rfl
  | succ n =>
    have hpos : ((n+1:ℕ):ZMod p) ≠ 0 := fun hz => Nat.not_dvd_of_pos_of_lt
      (by omega : 0<n+1) ha ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    rw [if_neg hpos]
    have heq : (((n+1:ℕ):ZMod p))-1=(n:ZMod p) := by simp
    rw [heq,ZMod.val_natCast_of_lt (by omega : n<p)]
    have heq' : ((n+1:ℕ):ZMod p)+1=((n+2:ℕ):ZMod p) := by push_cast; ring
    rw [heq']
    by_cases ht : n+2=p
    · rw [ht,ZMod.natCast_self,map_zero,mul_zero,zero_mul]
      have odd := Nat.Prime.mod_two_eq_one_iff_ne_two.mpr (show p≠2 by omega)
      rw [show n=2*(n/2)+1 by omega,gauss_odd,mul_zero]
    · have hl : n+2<p := by omega
      rw [ZMod.val_natCast_of_lt hl]
      simpa [map_ofNat] using gauss_step (p:=p) s n hl

section OscillatorBasis

variable {M : Type*} [AddCommGroup M] [Module k M]

private theorem comm_linear (W D : Module.End k M) (r s t u : k) :
    (r • W+s • D)*(t • W+u • D) - (t • W+u • D)*(r • W+s • D) =
      (s*t-r*u) • (D*W-W*D) := by
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,smul_smul,smul_sub,sub_smul]
  module

private theorem expand_quadratic (P B : Module.End k M) (r s : k) :
    (P+B)^2+(r • P+s • B)^2+(P+B+(r • P+s • B))^2 =
      (1+r^2+(1+r)^2) • (P*P) + (1+s^2+(1+s)^2) • (B*B) +
        (1+r*s+(1+r)*(1+s)) • (P*B+B*P) := by
  simp only [pow_two,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,smul_smul,smul_add]
  module

/-- The sum-of-squares Hamiltonian in the two polarized generators. -/
theorem hamiltonian_identity (P B : Module.End k M) (ω : k) (hω : ω^2+ω+1=0) :
    (P+B)^2+(ω • P+ω^2 • B)^2+(P+B+(ω • P+ω^2 • B))^2 = (3:k) • (P*B+B*P) := by
  rw [expand_quadratic]
  have e₁ : 1+ω^2+(1+ω)^2=0 := by linear_combination 2*hω
  have e₂ : 1+(ω^2)^2+(1+ω^2)^2=0 := by linear_combination 2*(ω^2-ω+1)*hω
  have e₃ : 1+ω*ω^2+(1+ω)*(1+ω^2)=3 := by linear_combination (2*ω-1)*hω
  simp [e₁,e₂,e₃]

private theorem bracket_apply (P B : Module.End k M) (κ : k) (h : B*P-P*B=κ • 1) (v : M) :
    B (P v) = P (B v) + κ • v := by
  have he := congrArg (fun g : Module.End k M => g v) h
  change B (P v)-P (B v)=κ • v at he
  exact sub_eq_iff_eq_add'.mp he

private theorem lower_powers (P B : Module.End k M) (κ : k) (h : B*P-P*B=κ • 1)
    (v : M) (hv : B v=0) (n : ℕ) :
    B ((P^(n+1)) v) = ((n+1:k)*κ) • ((P^n) v) := by
  induction n with
  | zero => simpa [hv] using bracket_apply P B κ h v
  | succ n ih =>
    rw [pow_succ' P (n+1),Module.End.mul_apply,bracket_apply P B κ h,ih,map_smul]
    rw [← Module.End.mul_apply,← pow_succ']
    push_cast
    module

theorem number_eigenstate (P B : Module.End k M) (κ : k) (h : B*P-P*B=κ • 1)
    (v : M) (hv : B v=0) (n : ℕ) :
    ((3:k) • (P*B+B*P)) ((P^n) v) = (3*κ*(2*n+1)) • ((P^n) v) := by
  have hp : P (B ((P^n) v)) = ((n:k)*κ) • ((P^n) v) := by
    cases n with
    | zero => simp [hv]
    | succ j =>
      rw [lower_powers P B κ h v hv j,map_smul,← Module.End.mul_apply,← pow_succ']
      simp
  change (3:k) • (P (B ((P^n) v)) + B (P ((P^n) v))) = _
  rw [bracket_apply P B κ h,hp]
  module

theorem state_nonzero (P B : Module.End k M) (κ : k) (hκ : κ ≠ 0) (h : B*P-P*B=κ • 1)
    (v : M) (hv : B v=0) (hv0 : v≠0) (n : ℕ) (hn : n<p) : (P^n) v≠0 := by
  induction n with
  | zero => simpa using hv0
  | succ n ih =>
    intro hz
    have he := lower_powers P B κ h v hv n
    rw [hz,map_zero] at he
    have ha : (((n+1:ℕ) : ZMod p)) ≠ 0 := fun hg => Nat.not_dvd_of_pos_of_lt
      (by omega : 0<n+1) hn ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hg)
    have hc := (algebraMap (ZMod p) k).injective.ne ha
    rw [map_natCast,map_zero] at hc
    have hc' : (n+1:k)≠0 := by exact_mod_cast hc
    exact (smul_ne_zero (mul_ne_zero hc' hκ) (ih (by omega))) he.symm

end OscillatorBasis

/-- The two reverse-polarized operators on the initial polynomial lattice. -/
def polarP (ω κ : k) : Module.End k (ZMod p → k) :=
  (κ*ω^2) • raise + (-κ) • lower (1:k)

def polarB (ω κ : k) : Module.End k (ZMod p → k) :=
  (-κ*ω) • raise + κ • lower (1:k)

theorem polar_relation (ω κ : k) (hnorm : κ*(ω^2-ω)=1) :
    polarB (p:=p) ω κ*polarP ω κ - polarP ω κ*polarB ω κ = κ • 1 := by
  rw [polarB,polarP,comm_linear,derivative_variable]
  congr 1
  linear_combination κ*hnorm

theorem polar_kernel (hp : 5 ≤ p) (ω κ : k) : polarB (p:=p) ω κ (gaussian ω)=0 := by
  change (-κ*ω) • (raise (gaussian (p:=p) ω)) + κ • (lower (1:k) (gaussian ω)) = 0
  rw [gaussian_equation hp,smul_smul]
  module


theorem polar_invert (ω κ : k) (hnorm : κ*(ω^2-ω)=1) :
    polarP (p:=p) ω κ + polarB ω κ = raise ∧
      ω • polarP (p:=p) ω κ + ω^2 • polarB ω κ = lower (1:k) := by
  constructor
  · calc
      _ = (κ*(ω^2-ω)) • (raise : Module.End k (ZMod p → k)) := by
        unfold polarP polarB
        module
      _ = _ := by simp [hnorm]
  · calc
      _ = (κ*(ω^2-ω)) • (lower (p:=p) (1:k)) := by
        unfold polarP polarB
        module
      _ = _ := by simp [hnorm]

/-- The quadratic leading operator of the graph block in the ordinary coefficient basis. -/
def hamiltonian : Module.End k (ZMod p → k) :=
  raise^2+(lower (1:k))^2+(raise+lower (1:k))^2

/-- Eigenstates obtained by applying the polarized raising operator to a finite Gaussian. -/
def state (ω κ : k) (i : ZMod p) : ZMod p → k := (polarP ω κ ^ i.val) (gaussian ω)

theorem hamiltonian_state (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1)
    (i : ZMod p) : hamiltonian (state ω κ i) = oscillatorValue κ i • state ω κ i := by
  obtain ⟨hW,hD⟩ := polar_invert (p:=p) ω κ hnorm
  unfold hamiltonian
  rw [← hW,← hD,hamiltonian_identity _ _ ω hω]
  unfold state
  rw [number_eigenstate _ _ κ (polar_relation ω κ hnorm) _ (polar_kernel hp ω κ)]
  have hval : algebraMap (ZMod p) k i = (i.val:k) := by
    simpa using (map_natCast (algebraMap (ZMod p) k) i.val)
  congr 1
  simp only [oscillatorValue,map_mul,map_add,map_one,map_ofNat,hval]
  ring

theorem states_independent (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1) :
    LinearIndependent k (state (p:=p) ω κ) := by
  have hκ : κ≠0 := by rintro rfl; simp at hnorm
  apply Module.End.eigenvectors_linearIndependent' (hamiltonian (p:=p)) (oscillatorValue κ)
    (oscillator_values_injective hp hκ)
  exact fun i => ⟨Module.End.mem_eigenspace_iff.mpr (hamiltonian_state hp ω κ hω hnorm i),
    state_nonzero _ _ κ hκ (polar_relation ω κ hnorm) _ (polar_kernel hp ω κ) (gaussian_ne_zero ω)
      i.val (ZMod.val_lt i)⟩

/-- A full eigenbasis for the actual leading operator in coefficient coordinates. -/
noncomputable def stateBasis (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1) :
    Basis (ZMod p) k (ZMod p → k) :=
  basisOfLinearIndependentOfCardEqFinrank (states_independent hp ω κ hω hnorm)
    (Module.finrank_fintype_fun_eq_card k).symm

theorem stateBasis_apply (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1) (i : ZMod p) :
    stateBasis hp ω κ hω hnorm i = state ω κ i := by
  simp [stateBasis]


/-- The explicit change of basis intertwines the coefficient-space operator with the diagonal oscillator. -/
theorem state_coordinates (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1)
    (f : ZMod p → k) : (stateBasis hp ω κ hω hnorm).equivFun (hamiltonian f) =
      oscillator κ ((stateBasis hp ω κ hω hnorm).equivFun f) := by
  let b := stateBasis hp ω κ hω hnorm
  have heq : b.equivFun.toLinearMap.comp hamiltonian = (oscillator κ).comp b.equivFun.toLinearMap := by
    apply b.ext
    intro i
    change b.equivFun (hamiltonian (b i)) = oscillator κ (b.equivFun (b i))
    have hi : hamiltonian (b i) = oscillatorValue κ i • b i := by
      simpa only [b,stateBasis_apply] using hamiltonian_state hp ω κ hω hnorm i
    rw [hi,map_smul]
    funext j
    change oscillatorValue κ i * b.equivFun (b i) j = oscillatorValue κ j * b.equivFun (b i) j
    simp only [Basis.equivFun_self]
    split_ifs with hij
    · rw [hij]
    · simp
  exact congrArg (fun g : Module.End k (ZMod p → k) => g f) heq

private theorem state_eigenline (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1)
    (j : ZMod p) (f : ZMod p → k) (hf : hamiltonian f = oscillatorValue κ j • f) :
    ∃ a : k, f=a • state ω κ j := by
  let b := stateBasis hp ω κ hω hnorm
  have he := state_coordinates hp ω κ hω hnorm f
  change b.equivFun (hamiltonian f) = oscillator κ (b.equivFun f) at he
  rw [hf,map_smul] at he
  have hκ : κ≠0 := by rintro rfl; simp at hnorm
  refine ⟨b.equivFun f j, ?_⟩
  apply b.equivFun.injective
  rw [← stateBasis_apply hp ω κ hω hnorm j]
  change b.equivFun f = b.equivFun ((b.equivFun f j) • b j)
  rw [map_smul]
  funext i
  change b.equivFun f i = b.equivFun f j * b.equivFun (b j) i
  rw [Basis.equivFun_self]
  split_ifs with h
  · simp [h]
  · rw [mul_zero]
    have hi : oscillatorValue κ j * b.equivFun f i = oscillatorValue κ i * b.equivFun f i := congrFun he i
    by_contra hn
    exact h (oscillator_values_injective hp hκ (mul_right_cancel₀ hn hi))

/-- Nilpotence at the upper end of the genuine polarized ladder. -/
theorem polar_nilpotent (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1) :
    (polarP (p:=p) ω κ)^p=0 := by
  let P := polarP (p:=p) ω κ
  let B := polarB (p:=p) ω κ
  let v := gaussian (p:=p) ω
  have heig : hamiltonian ((P^p) v) = oscillatorValue κ (0:ZMod p) • ((P^p) v) := by
    obtain ⟨hW,hD⟩ := polar_invert (p:=p) ω κ hnorm
    unfold hamiltonian
    rw [← hW,← hD,hamiltonian_identity _ _ ω hω]
    rw [number_eigenstate P B κ (polar_relation ω κ hnorm) v (polar_kernel hp ω κ)]
    have hchar : (p:k)=0 := by
      simpa only [map_zero,map_natCast] using congrArg (algebraMap (ZMod p) k) (ZMod.natCast_self p)
    simp [oscillatorValue,hchar,mul_comm,map_ofNat]
  obtain ⟨a,ha⟩ := state_eigenline hp ω κ hω hnorm 0 _ heig
  change (P^p) v = a • _ at ha
  have ha' : (P^p) v=a • v := by simpa only [state,ZMod.val_zero,pow_zero,Module.End.one_apply] using ha
  have hop : P^p=a • 1 := by
    apply (stateBasis hp ω κ hω hnorm).ext
    intro i
    rw [stateBasis_apply]
    change (P^p) ((P^i.val) v)=a • (P^i.val) v
    rw [← Module.End.mul_apply,← pow_add,Nat.add_comm,pow_add,Module.End.mul_apply,ha',map_smul]
  have hk : P (gaussian (ω^2))=0 := by
    change (κ*ω^2) • (raise (gaussian (p:=p) (ω^2))) + (-κ) • (lower (1:k) (gaussian (ω^2))) = 0
    rw [gaussian_equation hp,smul_smul]
    module
  have hz : (P^p) (gaussian (ω^2))=0 := by
    have he : P^p=P^(p-1)*P := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤p)]
    rw [he,Module.End.mul_apply,hk,map_zero]
  rw [hop] at hz
  change a • gaussian (p:=p) (ω^2) = 0 at hz
  have := (smul_eq_zero.mp hz).resolve_right (gaussian_ne_zero _)
  simpa [this] using hop


theorem polarP_state (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1)
    (j : ZMod p) : polarP ω κ (state ω κ j) = if j+1=0 then 0 else state ω κ (j+1) := by
  unfold state
  rw [← Module.End.mul_apply,← pow_succ']
  have hj := ZMod.val_lt j
  by_cases h : j+1=0
  · rw [if_pos h]
    have hj' : j.val+1=p := by
      have hz : (((j.val+1:ℕ):ZMod p))=0 := by simpa using h
      exact le_antisymm (by omega) (Nat.le_of_dvd (by omega) ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz))
    rw [hj',polar_nilpotent hp ω κ hω hnorm]
    rfl
  · rw [if_neg h]
    have hb : j.val+1<p := by
      by_contra hl
      have he : j.val+1=p := by omega
      apply h
      simpa using congrArg (fun n : ℕ => (n : ZMod p)) he
    rw [ZMod.val_add_of_lt (by simpa [ZMod.val_one] using hb),ZMod.val_one]

theorem polarB_state (hp : 5≤p) (ω κ : k) (hnorm : κ*(ω^2-ω)=1)
    (j : ZMod p) : polarB ω κ (state ω κ j) =
      (κ * algebraMap (ZMod p) k j) • state ω κ (j-1) := by
  by_cases h : j=0
  · subst j
    simpa [state] using polar_kernel hp ω κ
  · have hpos : 0<j.val := by have nz := (ZMod.val_eq_zero j).not.mpr h; omega
    have he : j.val=(j.val-1)+1 := by omega
    have hs : (j-1).val=j.val-1 := by rw [ZMod.val_sub (by simp [ZMod.val_one];omega), ZMod.val_one]
    unfold state
    rw [hs]
    conv_lhs => rw [he]
    rw [lower_powers _ _ κ (polar_relation ω κ hnorm) _ (polar_kernel hp ω κ)]
    congr 1
    have hcast : algebraMap (ZMod p) k j=(j.val:k) := by simpa using (map_natCast (algebraMap (ZMod p) k) j.val)
    rw [hcast,mul_comm κ]
    congr 1
    simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n:k)) he.symm

omit [Algebra (ZMod p) k] in
private theorem basis_conj_eq (b : Basis (ZMod p) k (ZMod p → k)) (T S : Module.End k (ZMod p → k))
    (h : ∀ j, b.equivFun (T (b j))=S (b.equivFun (b j))) : b.equivFun.conjRingEquiv T=S := by
  have ht : b.equivFun.toLinearMap.comp T=S.comp b.equivFun.toLinearMap := b.ext h
  apply LinearMap.ext
  intro f
  have he := congrArg (fun g : Module.End k (ZMod p → k) => g (b.equivFun.symm f)) ht
  change b.equivFun (T (b.equivFun.symm f))=S (b.equivFun (b.equivFun.symm f)) at he
  simpa only [LinearEquiv.apply_symm_apply] using he

omit [Algebra (ZMod p) k] in
private theorem basis_ray (b : Basis (ZMod p) k (ZMod p → k)) (j : ZMod p) :
    b.equivFun (b j)=ray j 1 := by
  funext i
  simp [Basis.equivFun_self,ray,eq_comm]

theorem polar_coordinates (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0) (hnorm : κ*(ω^2-ω)=1) :
    let e := (stateBasis hp ω κ hω hnorm).equivFun
    e.conjRingEquiv (polarP ω κ)=raise ∧ e.conjRingEquiv (polarB ω κ)=lower κ := by
  let b := stateBasis hp ω κ hω hnorm
  constructor
  · apply basis_conj_eq b
    intro j
    have h : polarP ω κ (b j) = if j+1=0 then 0 else b (j+1) := by
      simpa only [b,stateBasis_apply] using polarP_state hp ω κ hω hnorm j
    rw [h,basis_ray,raise_ray]
    split_ifs with hz
    · rw [map_zero]; funext i; simp [ray]
    · rw [basis_ray]
  · apply basis_conj_eq b
    intro j
    have h : polarB ω κ (b j) = (κ * algebraMap (ZMod p) k j) • b (j-1) := by
      simpa only [b,stateBasis_apply] using polarB_state hp ω κ hnorm j
    rw [h,map_smul,basis_ray,basis_ray,lower_ray]
    funext i
    by_cases hi : i=j-1 <;> simp [ray,hi]

end Heisenberg.LadderPairing
