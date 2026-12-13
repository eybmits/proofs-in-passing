import Std

/-! A five-vertex graph between two anchored vertices on a seven-cycle.
The ten low bits encode the edges 01, 02, 03, 04, 12, 13, 14, 23, 24, 34.
All order counts below are oriented. -/
namespace FiveRoutes

def takeOrders : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, vs => vs.flatMap fun i => (takeOrders k (vs.erase i)).map (i :: ·)

def orders := takeOrders 5 [0,1,2,3,4]

def bit (a b : Nat) : Nat :=
  let i := min a b
  let j := max a b
  2 ^ (([0,4,7,9,10][i]?.getD 0) + (j-i-1))

def inside (g edges : Nat) : Bool := (g &&& edges) == edges

def route : List Nat → Nat
 | a::b::t => bit a b ||| route (b::t)
 | _ => 0

def starts (far : Bool) (x : Nat) := x == 0 || x == (if far then 2 else 1)
def ends (far : Bool) (x : Nat) := x == 4 || x == (if far then 1 else 0)

def rim (far : Bool) : Nat := if far then 1+128+512 else 16+128+512

def spans (far : Bool) (g : Nat) : Bool :=
  orders.any fun w =>
    starts far (w.headD 5) && ends far (w.getLast?.getD 5) && inside g (route w)

/-- Ignore the last element, which is uniquely determined by the first four. -/
def four (g : Nat) : Nat :=
  orders.countP fun w => inside g (route (w.take 4))

def splitWays (g : Nat) (w : List Nat) : Nat :=
  (List.range 6).countP fun cut => inside g (route (w.take cut) ||| route (w.drop cut))

def twoRuns (g : Nat) : Nat :=
  (orders.map (splitWays g)).sum

def size (g : Nat) : Nat := (List.range 10).countP fun i => g.testBit i

def applies (far : Bool) (g : Nat) : Bool :=
  inside g (rim far) && !(spans far g)

def check (g : Nat) : Bool :=
  if applies false g || applies true g then
    four g ≤ 24 && twoRuns g ≤ 56 && size g ≤ 6
  else true

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem inventory : orders.length = 120 := by decide
private theorem checked : (List.range 1024).all check = true := by decide

theorem limits (g : Nat) (hg : g < 1024) (far : Bool)
    (hbase : inside g (rim far) = true) (hno : spans far g = false) :
    four g ≤ 24 ∧ twoRuns g ≤ 56 ∧ size g ≤ 6 := by
  have hc := List.all_eq_true.mp checked g (List.mem_range.mpr hg)
  have ha : applies false g || applies true g := by
    cases far <;> simp [applies,hbase,hno]
  simpa [check,ha,and_assoc] using hc

#print axioms limits
end FiveRoutes
