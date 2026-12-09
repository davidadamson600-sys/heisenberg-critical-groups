import Heisenberg.SevenLayersData

namespace Heisenberg.Seven.Layers

private theorem cast_value (c : Cert) (j : I) (v : Vertex 7) :
    (value c j v : S) = (potential c j v : S) := by
  by_cases hv : v = origin 7
  · subst v
    simp [value,potential,origin]
  · have hraw : (v : RawVertex) ≠ (0,0,0) := hv
    simp only [value,if_neg hraw,potential,dif_neg hv,num]
    split_ifs <;> simp

private theorem cast_lower (c : Cert) (i j : I) : (lower c i j : S) = V c i j := by
  unfold lower V
  split <;> simp

/-- The natural-number test has exactly the six entries of the graph stencil,
including the inverse twist term z−x+1−t. -/
private theorem test_iff (t : ZMod 7) (c : Cert) (i j : I) :
    test t c i j = true ↔
      let v := coord (idx c.row i)
      let f := value c j
      (6*f v)%343 = (f (stepA v) + f (stepB v) + f (stepC t v) +
        f (backA v) + f (backB v) + f (backC t v) + lower c i j * diag c j)%343 := by
  unfold test coord
  generalize rawCoord (idx c.row i) = v
  rcases v with ⟨x,y,z⟩
  exact beq_iff_eq

theorem check_local (t : ZMod 7) (c : Cert) (h : tableCheck t c = true) (i j : I) :
    Local t c i j := by
  have he := (test_iff t c i j).mp (test_of_table t c h i j)
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ 343).mpr he
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, cast_value, cast_lower] at hm
  unfold Local sixTerm
  rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_eq_iff_eq_add']
  simpa only [Int.cast_add] using hm

end Heisenberg.Seven.Layers
