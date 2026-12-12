import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! Independent verification of the known n=28, distance-six code of
Giannisis Manes, Subramanian and Jiang (arXiv:2610.00561, Supplement VII.3).
Coordinates are unnormalized binary monomial coefficients, in creation-operator
convention with squared norms (28-j)! j!. -/
namespace FiveLoss.Upper28

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Integer coordinates of a + b*s + (c+d*s)*t. -/
structure Q4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

def zero : Q4 := ⟨0,0,0,0⟩
def plus (x y : Q4) : Q4 := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def scale (k : ℕ) (x : Q4) : Q4 := ⟨k*x.a,k*x.b,k*x.c,k*x.d⟩
def bar (x : Q4) : Q4 := ⟨x.a,x.b,-x.c,-x.d⟩

def times (x y : Q4) : Q4 :=
  let a := x.c*y.c + 5217*x.d*y.d
  let b := x.c*y.d + x.d*y.c
  ⟨x.a*y.a + 5217*x.b*y.b + 152035001902*a - 3976367230*5217*b,
   x.a*y.b + x.b*y.a + 152035001902*b - 3976367230*a,
   x.a*y.c + 5217*x.b*y.d + x.c*y.a + 5217*x.d*y.b,
   x.a*y.d + x.b*y.c + x.c*y.b + x.d*y.a⟩

def u : ℕ → Q4
  | 2 => ⟨184010128848, 0, 0, 0⟩
  | 6 => ⟨-1913505305376, -7392584640, 9018240, -36288⟩
  | 10 => ⟨12643268288560, -312562874624, 26580736, 0⟩
  | 14 => ⟨116223355349568, -924126627456, 215218944, -590976⟩
  | 18 => ⟨12643268288560, -312562874624, 26580736, 0⟩
  | 22 => ⟨-1913505305376, -7392584640, 9018240, -36288⟩
  | 26 => ⟨184010128848, 0, 0, 0⟩
  | _ => ⟨0, 0, 0, 0⟩

def v : ℕ → Q4
  | 0 => ⟨-16851916696, 190922552, -34963, 81⟩
  | 4 => ⟨-713468514024, -313081272, -3774897, 16443⟩
  | 8 => ⟨-39559563707832, 73107968472, -1891323, -18711⟩
  | 12 => ⟨-28735566648264, 709032963240, -137507265, 333963⟩
  | 16 => ⟨-28735566648264, 709032963240, -137507265, 333963⟩
  | 20 => ⟨-39559563707832, 73107968472, -1891323, -18711⟩
  | 24 => ⟨-713468514024, -313081272, -3774897, 16443⟩
  | 28 => ⟨-16851916696, 190922552, -34963, 81⟩
  | _ => ⟨0, 0, 0, 0⟩

/-- Derivative coefficient for l total losses, k from the y mode, with j
surviving y quanta. The original y occupation was j+k. -/
def derivCoef (l k j : ℕ) : ℕ :=
  (28-(j+k)).descFactorial (l-k) * (j+k).descFactorial k

def weight (l k h j : ℕ) : ℕ :=
  (28-l-j).factorial * j.factorial * derivCoef l k j * derivCoef l h j

def contraction (l k h : ℕ) (x y : ℕ → Q4) : Q4 :=
  ((List.range (29-l)).map fun j =>
    scale (weight l k h j) (times (bar (x (j+k))) (y (j+h)))).foldr plus zero

def identities (l k h : ℕ) : Prop :=
  contraction l k h u v = zero ∧ contraction l k h v u = zero ∧
  contraction l k h v v = scale 3 (contraction l k h u u)

instance (l k h : ℕ) : Decidable (identities l k h) := by unfold identities; infer_instance

def verified (l : ℕ) : Bool :=
  (List.range (l+1)).all fun k => (List.range (l+1)).all fun h => decide (identities l k h)

private theorem v0 : verified 0 = true := by decide +kernel
private theorem v1 : verified 1 = true := by decide +kernel
private theorem v2 : verified 2 = true := by decide +kernel
private theorem v3 : verified 3 = true := by decide +kernel
private theorem v4 : verified 4 = true := by decide +kernel
private theorem v5 : verified 5 = true := by decide +kernel

/-- The 91 exact quartic-algebra identities, including both off-diagonals. -/
theorem exact91 {l k h : ℕ} (hl : l ≤ 5) (hk : k ≤ l) (hh : h ≤ l) : identities l k h := by
  have v : verified l = true := by
    interval_cases l
    · exact v0
    · exact v1
    · exact v2
    · exact v3
    · exact v4
    · exact v5
  have w := List.all_eq_true.mp v k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp w h (List.mem_range.mpr (by omega)))

def A0 : ℕ := 84238449374774940978659991271114486881189888000000
def A1 : ℕ := 654006763729513812967773287020594672435200000000

theorem exactNorm : contraction 0 0 0 u u = ⟨A0,A1,0,0⟩ := by decide +kernel

#print axioms exact91
#print axioms exactNorm
end FiveLoss.Upper28
