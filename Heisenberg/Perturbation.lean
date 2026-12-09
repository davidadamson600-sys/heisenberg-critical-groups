import Heisenberg.Oscillator

namespace Heisenberg.Perturbation

variable {k : Type*} [Field k]

/-- Coefficient at displacement d after m raising/lowering steps on integer indices. -/
def walk (κ n : k) : ℕ → ℤ → k
  | 0, d => if d=0 then 1 else 0
  | m+1, d => walk κ n m (d-1) + κ*(n+((d+1:ℤ):k))*walk κ n m (d+1)

theorem diagonal_moments (κ n : k) :
    2*walk κ n 4 0 = 3*κ^2*((2*n+1)^2+1) ∧
    2*walk κ n 6 0 = 5*κ^3*(2*n+1)*((2*n+1)^2+5) ∧
    8*walk κ n 8 0 = 35*κ^4*((2*n+1)^4+14*(2*n+1)^2+9) := by
  norm_num [walk]
  constructor <;> (try constructor) <;> ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]

/-- On the p basis vectors, P raises the index with coefficient one and B lowers
with coefficient κ(n+d), where n is the central index and d the displacement. -/
def ladderPower (κ : k) (n : ZMod p) : ℕ → ZMod p → k
  | 0, d => if d=0 then 1 else 0
  | m+1, d => ladderPower κ n m (d-1) +
      κ * algebraMap (ZMod p) k (n+d+1) * ladderPower κ n m (d+1)

theorem lift_walk (κ : k) (n : ZMod p) (m : ℕ) (d : ℤ) (h : m+d.natAbs < p) :
    ladderPower κ n m (d : ZMod p) = walk κ (algebraMap (ZMod p) k n) m d := by
  induction m generalizing d with
  | zero =>
    have hd : (d : ZMod p) = 0 ↔ d=0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
      constructor
      · intro hdiv
        have he : d.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
        exact Int.natAbs_eq_zero.mp he
      · rintro rfl; simp
    simp [ladderPower, walk, hd]
  | succ m ih =>
    have h₁ : m+(d-1).natAbs < p := by omega
    have h₂ : m+(d+1).natAbs < p := by omega
    have hsub := ih (d-1) h₁
    have hadd := ih (d+1) h₂
    push_cast at hsub hadd
    simp [ladderPower,walk,hsub,hadd,add_assoc]

/-- The fourth, sixth and eighth central moments used in the perturbation calculation,
with all denominators cleared, on the actual p-dimensional ladder. -/
theorem central_moments (hp : 11 ≤ p) (κ : k) (hκ : 3*κ^2+1 = 0) :
    2*ladderPower κ (middle p) 4 0 = -1 ∧
    ladderPower κ (middle p) 6 0 = 0 ∧
    8*ladderPower κ (middle p) 8 0 = 35 := by
  let n := algebraMap (ZMod p) k (middle p)
  have hc : algebraMap (ZMod p) k 2 = 2 := by rw [show (2 : ZMod p) = 1+1 by ring, map_add, map_one]; ring
  have hm : 2*n+1 = 0 := by
    simpa only [map_add, map_mul, map_one, map_zero, hc, n] using congrArg (algebraMap (ZMod p) k) (middle_eq (p := p) (by omega))
  have lift₀ (m : ℕ) (h : m ≤ 8) : ladderPower κ (middle p) m 0 = walk κ n m 0 := by
    simpa [n] using lift_walk κ (middle p) m 0 (by simpa using (show m<p by omega))
  rw [lift₀ 4 (by decide), lift₀ 6 (by decide), lift₀ 8 (by decide)]
  obtain ⟨h₄,h₆,h₈⟩ := diagonal_moments κ n
  rw [hm] at h₄ h₆ h₈
  simp only [zero_pow (by decide : 2≠0), zero_pow (by decide : 4≠0), zero_add,
    mul_one,mul_zero,zero_mul] at h₄ h₆ h₈
  have h2 : (2:k) ≠ 0 := by
    simpa only [hc, map_zero] using (algebraMap (ZMod p) k).injective.ne (two_ne (p := p) (by omega))
  constructor
  · linear_combination h₄ + hκ
  constructor
  · exact (mul_eq_zero.mp h₆).resolve_left h2
  · linear_combination h₈ + (105*κ^2-35)*hκ

end Heisenberg.Perturbation
