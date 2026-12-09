import Heisenberg.AbelianLattice

namespace Heisenberg.Branches
open AbelianLattice
noncomputable section

abbrev A (k : Type*) [Field k] (p : ℕ) := Presented k p false

def xGen (k : Type*) [Field k] (p : ℕ) : A k p := gen p false false
def yGen (k : Type*) [Field k] (p : ℕ) : A k p := gen p false true

def augmentation (k : Type*) [Field k] (p : ℕ) : Ideal (A k p) :=
  Ideal.span {xGen k p,yGen k p}

end
end Heisenberg.Branches
