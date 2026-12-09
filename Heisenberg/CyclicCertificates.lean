import Init

/-!
Finite determinant certificates with exact integer coefficients.
The table `q` represents a polynomial Q of degree less than p. A certificate
checks D = (Z−1)^d Q + k(1+Z+⋯+Z^(p−1)) modulo Z^p−1, together with
Q(1) ≠ 0 modulo p. The interpretation in the cyclotomic order is proved in
CyclicEvaluation. All vector entries are computed with integer arithmetic.
-/

namespace Heisenberg.CyclicCertificates

abbrev Vec := Array Int

def read (a : Vec) (i : Nat) : Int := a[i]?.getD 0

def tab (p : Nat) (f : Nat → Int) : Vec := ((List.range p).map f).toArray

def scalar (p : Nat) (a : Int) : Vec := tab p fun i => if i=0 then a else 0

def constant (p : Nat) (a : Int) : Vec := tab p fun _ => a

def add (p : Nat) (u v : Vec) : Vec := tab p fun i => read u i + read v i

def sub (p : Nat) (u v : Vec) : Vec := tab p fun i => read u i - read v i

def scale (p : Nat) (a : Int) (u : Vec) : Vec := tab p fun i => a*read u i

def shift (p : Nat) (a : Int) (u : Vec) : Vec :=
  tab p fun i => read u (((i : Int)-a) % (p : Int)).toNat

/-- A step of the matrix product applied to one of its two columns. -/
def advance (p t x : Nat) (uv : Vec × Vec) : Vec × Vec :=
  let u := uv.1
  let v := uv.2
  let up := sub p (sub p (sub p (scale p 6 u) (shift p x u)) (shift p (-(x:Int)) u))
    (add p v (shift p (-(x:Int)+1-(t:Int)) v))
  let vp := add p u (shift p ((x:Int)+(t:Int)) u)
  (up,vp)

def column (p t j : Nat) : Nat → Vec × Vec
  | 0 => (scalar p (if j=0 then 1 else 0),scalar p (if j=1 then 1 else 0))
  | x+1 => advance p t x (column p t j x)

def det (p t : Nat) : Vec :=
  sub p (add p (column p t 0 p).1 (column p t 1 p).2) (scalar p 4)

/-- Repeated cyclic first difference represents multiplication by (Z−1)^d. -/
def difference (p : Nat) (u : Vec) : Nat → Vec
  | 0 => u
  | d+1 => sub p (shift p 1 (difference p u d)) (difference p u d)

def total (u : Vec) : Nat → Int
  | 0 => 0
  | n+1 => total u n + read u n

def Checked (p t d : Nat) (q : Vec) (k : Int) : Prop :=
  det p t = add p (difference p q d) (constant p k) ∧ total q p % (p:Int) ≠ 0

instance (p t d : Nat) (q : Vec) (k : Int) : Decidable (Checked p t d q k) :=
  inferInstanceAs (Decidable (_ = _ ∧ _ ≠ _))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def q_5_0 : Vec := #[0, -666, -1179, -666, 0]

theorem check_5_0 : Checked 5 0 6 q_5_0 (12) := by decide

def q_5_2 : Vec := #[579, 966, 579, 0, 0]

theorem check_5_2 : Checked 5 2 8 q_5_2 (12) := by decide

def q_5_3 : Vec := #[0, -840, -1458, -840, 0]

theorem check_5_3 : Checked 5 3 6 q_5_3 (12) := by decide

def q_7_0 : Vec := #[0, 63954, 145899, 183843, 145899, 63954, 0]

theorem check_7_0 : Checked 7 0 8 q_7_0 (36) := by decide

def q_7_2 : Vec := #[0, 74979, 171168, 215649, 171168, 74979, 0]

theorem check_7_2 : Checked 7 2 8 q_7_2 (36) := by decide

def q_7_3 : Vec := #[0, 89415, 203400, 255690, 203400, 89415, 0]

theorem check_7_3 : Checked 7 3 8 q_7_3 (36) := by decide

def q_7_4 : Vec := #[0, 96096, 217980, 273678, 217980, 96096, 0]

theorem check_7_4 : Checked 7 4 8 q_7_4 (36) := by decide

def q_19_4 : Vec := #[436110848144854053383682, 1030526167333514420927307, 1718831906797266390792945, 2426439497141688397910376, 3076668663315468518719518, 3599056927684481215815063, 3936995337332108286282729, 4053862955720833917438843, 3936995337332108286282729, 3599056927684481215815063, 3076668663315468518719518, 2426439497141688397910376, 1718831906797266390792945, 1030526167333514420927307, 436110848144854053383682, 0, -230547076329137948806107, -230547076329137948806107, 0]

theorem check_19_4 : Checked 19 4 24 q_19_4 (55188) := by decide

end Heisenberg.CyclicCertificates
