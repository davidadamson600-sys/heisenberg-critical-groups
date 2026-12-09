import Init

namespace Heisenberg.Certificates

/-! Coefficient arithmetic for the transfer recurrence in Section 8.
A vector of length p represents a polynomial modulo Z^p-1 with coefficients
in ℤ/p³. All subtractions below add a large enough multiple of the modulus. -/

abbrev Coeffs := Array Nat

private def tab (p : Nat) (f : Nat → Nat) : Coeffs := ((List.range p).map f).toArray

private def column (p t : Nat) (first : Bool) : Coeffs × Coeffs :=
  let m := p^3
  let one := tab p fun i => if i = 0 then 1 else 0
  let zero := tab p fun _ => 0
  (List.range p).foldl (fun uv x =>
    let u := uv.1
    let v := uv.2
    let up := tab p fun i =>
      (6*u[i]! + 4*m - u[(i+p-x)%p]! - u[(i+x)%p]! -
        v[i]! - v[(i+x+p+t-1)%p]!) % m
    let vp := tab p fun i => (u[i]! + u[(i+2*p-x-t)%p]!) % m
    (up,vp)) (if first then (one,zero) else (zero,one))

/-- Coefficients of D in the 1,π,…,π^(p-2) basis modulo p³. -/
def piCoefficients (p t : Nat) : Coeffs :=
  let m := p^3
  let u := (column p (t%p) true).1
  let v := (column p (t%p) false).2
  let d := tab p fun i => (u[i]! + v[i]! + m - (if i = 0 then 4 else 0)) % m
  -- Eliminate Z^(p-1) using Φ_p(Z), then substitute Z = 1 + π by Horner's rule.
  (List.range (p-1)).reverse.foldl (fun (acc : Coeffs) i =>
    tab (p-1) fun j =>
      (acc[j]! + (if j = 0 then d[i]! + m - d[p-1]! else acc[j-1]!)) % m)
    (tab (p-1) fun _ => 0)

private def weight (p j c : Nat) : Nat :=
  j + (p-1) * (if c%p ≠ 0 then 0 else if c%(p^2) ≠ 0 then 1 else if c ≠ 0 then 2 else 3)

/-- Index, residue coefficient, and smallest weight certified by the available precision. -/
def leading (p t : Nat) : Nat × Nat × Nat :=
  let c := piCoefficients p t
  (List.range (p-1)).foldl (fun best j =>
    let w := weight p j c[j]!
    if w < best.2.2 then (j,c[j]!,w) else best) (0,0,3*(p-1))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem transfer_5 : leading 5 0 = (2,80,6) ∧ leading 5 2 = (0,100,8) ∧
    leading 5 3 = (2,40,6) := by decide

theorem transfer_7 : leading 7 0 = (2,329,8) ∧ leading 7 2 = (2,210,8) ∧
    leading 7 3 = (2,21,8) ∧ leading 7 4 = (2,105,8) := by decide

theorem transfer_19 : leading 19 4 = (6,4427,24) := by decide

end Heisenberg.Certificates
