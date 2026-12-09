import Heisenberg.BoundaryData
import Heisenberg.BlockInvolution
import Heisenberg.BlockSurjection

namespace Heisenberg.CentralRank

open AbelianValuation AbelianPairing

variable {p : ℕ} [Fact p.Prime] {t : ZMod p}
  {C : (Vertex p → ℤ) → (Vertex p → ℤ) → ZMod p}
  {R k : Type*} [CommRing R] [IsDomain R] [Field k] [Algebra (ZMod p) k]
  {ι : Order p →+* R} {h : R} {ρ : R →+* k}

/-- Count the distinct central residue rows on all integer-valued inputs.
The extension-field computation is used only in the lower bound. -/
theorem central_card (hp : 5≤p) (ω κ : k) (hω : ω^2+ω+1=0)
    (hnorm : κ*(ω^2-ω)=1) (hρ : ρ h=0) (hψ : ι (root p)=1+h^2) (hne : 1+h^2≠1)
    (data : TraceData p t C R k ι h ρ) (rows : HasRows t C) :
    Nat.card (Set.range C)=p^((depth t-1)^2) :=
  cardinality_from_words hp ω κ hω hnorm hρ hψ hne data rows
    (full_surjective p) (full_star_weight p)

end Heisenberg.CentralRank
