import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Ring

/-! Exact two-copy scalar constraints for a two-dimensional code at detection depth five. -/
namespace FiveLoss.TwoCopy
open scoped BigOperators

def sign (k : ℕ) : ℚ := if k % 2 = 0 then 1 else -1

def triangle (n k : ℕ) : ℚ :=
  ((n-k).factorial * k.factorial^2 : ℕ) / ((n+k+1).factorial : ℚ)

/-- Factorial formula for the rational SU(2) recoupling coefficient Mₗₐ. -/
def racah (n l a : ℕ) : ℚ :=
  let lo := n + max a l
  let hi := min (2*n) (n+a+l)
  let summand := fun z => sign z * ((z+1).factorial : ℚ) /
    (((z-n-a).factorial^2 * (z-n-l).factorial^2 * (2*n-z).factorial *
      (n+a+l-z).factorial^2 : ℕ) : ℚ)
  sign (n+l+a) * (2*l+1 : ℕ) * triangle n l * triangle n a *
    (((List.range (hi+1-lo)).map (fun i => summand (lo+i))).sum)

inductive Row
  | first | total | difference (l : ℕ) | coordinate (a : ℕ) | shadow (l : ℕ)
  deriving Repr, DecidableEq

def Row.valid (n : ℕ) : Row → Bool
  | .first | .total => true
  | .difference l => decide (1 ≤ l ∧ l ≤ n)
  | .coordinate a | .shadow a => decide (a ≤ n)

def Row.equality : Row → Bool
  | .first | .total => true
  | .difference l => decide (l ≤ 5)
  | _ => false

def Row.coeff (n : ℕ) : Row → ℕ → ℚ
  | .first, a => if a = 0 then 1 else 0
  | .total, _ => 1
  | .difference l, a => racah n l a - (if l = a then 1/2 else 0)
  | .coordinate b, a => if a = b then 1 else 0
  | .shadow l, a => sign a * racah n l a

def Row.rhs (n : ℕ) : Row → ℚ
  | .first => 4 / (n+1 : ℕ)
  | .total => 2
  | _ => 0

noncomputable def evaluate {n : ℕ} (x : Fin (n+1) → ℝ) (row : ℕ → ℚ) : ℝ :=
  ∑ a, (row a.val : ℝ) * x a

/-- All two-copy normalization, detection, coordinate and shadow constraints over ℝ. -/
def Feasible (n : ℕ) : Prop := ∃ x : Fin (n+1) → ℝ, ∀ row : Row, row.valid n = true →
  if row.equality then evaluate x (row.coeff n) = (row.rhs n : ℝ)
  else (row.rhs n : ℝ) ≤ evaluate x (row.coeff n)

/-- Signed Farkas multiplier. An inequality receives a nonpositive weight. -/
structure Term where
  row : Row
  weight : ℚ
  deriving Repr

def admissible (n : ℕ) (t : Term) : Bool :=
  t.row.valid n && (t.row.equality || decide (t.weight ≤ 0))

def col (n a : ℕ) : List Term → ℚ
  | [] => 0
  | t :: ts => t.weight * t.row.coeff n a + col n a ts

def rhs (n : ℕ) : List Term → ℚ
  | [] => 0
  | t :: ts => t.weight * t.row.rhs n + rhs n ts

private theorem evaluate_cons {n : ℕ} (x : Fin (n+1) → ℝ) (t : Term) (ts : List Term) :
    evaluate x (fun a => col n a (t :: ts)) =
      (t.weight : ℝ) * evaluate x (t.row.coeff n) + evaluate x (fun a => col n a ts) := by
  simp only [evaluate, col, Rat.cast_add, Rat.cast_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, Finset.mul_sum]

/-- A valid signed combination with zero coefficients and negative right side excludes all real vectors. -/
theorem exclude {n : ℕ} (ts : List Term) (hadm : ts.all (admissible n) = true)
    (hcol : ∀ a : Fin (n+1), col n a ts = 0) (hneg : rhs n ts < 0) : ¬ Feasible n := by
  rintro ⟨x, hx⟩
  have combined : ∀ us : List Term, us.all (admissible n) = true →
      evaluate x (fun a => col n a us) ≤ (rhs n us : ℝ) := by
    intro us
    induction us with
    | nil => simp [evaluate, col, rhs]
    | cons t us ih =>
      intro ha
      rw [List.all_cons] at ha
      obtain ⟨ht, hus⟩ := Bool.and_eq_true_iff.mp ha
      unfold admissible at ht
      obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.mp ht
      have hr := hx t.row hv
      have hterm : (t.weight : ℝ) * evaluate x (t.row.coeff n) ≤
          (t.weight : ℝ) * (t.row.rhs n : ℝ) := by
        by_cases he : t.row.equality = true
        · simp only [he, ↓reduceIte] at hr
          rw [hr]
        · simp only [he] at hr
          have hsign : t.weight ≤ 0 := by simpa [he] using hs
          exact mul_le_mul_of_nonpos_left hr (by exact_mod_cast hsign)
      rw [evaluate_cons, rhs, Rat.cast_add, Rat.cast_mul]
      exact add_le_add hterm (ih hus)
  have h := combined ts hadm
  have hz : evaluate x (fun a => col n a ts) = 0 := by simp [evaluate, hcol]
  rw [hz] at h
  have h' : (rhs n ts : ℝ) < 0 := by exact_mod_cast hneg
  exact (not_lt_of_ge h) h'

end FiveLoss.TwoCopy
