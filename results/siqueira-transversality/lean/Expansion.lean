module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Parameter derivatives along a word of quadratic branches. The strict growth
of derivative norms rules out a vanishing derivative at any closing relation.
Index zero denotes the critical value, and phase `ζ j` labels the step from
index `j` to `j+1`. -/

namespace QuadraticExpansion

private theorem product_lower_bound (d v : ℂ) :
    ‖d‖ * ‖v‖ - 1 ≤ ‖1 + d * v‖ := by
  simpa only [norm_mul, norm_one, add_comm (d * v)] using
    norm_sub_le_norm_add (d * v) (1 : ℂ)

/-- In the inhomogeneous recurrence, the first step enters the region
`‖v‖ > 2`, and every subsequent step strictly increases the norm. -/
theorem strictMono_norm_recurrence {d v : ℕ → ℂ}
    (hzero : v 0 = 1) (hstep : ∀ j, v (j+1) = 1 + d j * v j)
    (hfirst : 3 < ‖d 0‖) (hlater : ∀ j, (3:ℝ)/2 ≤ ‖d (j+1)‖) :
    StrictMono (fun j => ‖v j‖) := by
  have hbase : 2 < ‖v 1‖ := by
    have h := product_lower_bound (d 0) (v 0)
    rw [← hstep 0, hzero, norm_one, mul_one] at h
    linarith
  have grow (j : ℕ) (hj : 2 < ‖v (j+1)‖) :
      ‖v (j+1)‖ < ‖v (j+1+1)‖ := by
    have h := product_lower_bound (d (j+1)) (v (j+1))
    rw [← hstep] at h
    have hm := mul_le_mul_of_nonneg_right (hlater j) (norm_nonneg (v (j+1)))
    linarith
  have above (j : ℕ) : 2 < ‖v (j+1)‖ := by
    induction j with
    | zero => exact hbase
    | succ j ih => exact ih.trans (grow j ih)
  apply strictMono_nat_of_lt_succ
  intro j
  cases j with
  | zero => simpa only [hzero, norm_one] using (show (1:ℝ) < ‖v 1‖ by linarith)
  | succ j => exact grow j (above j)

/-- The orbit function of a marked sequence of phases, with parameter `c`. -/
def orbit (ζ : ℕ → ℂ) : ℕ → ℂ → ℂ
  | 0, c => c
  | j+1, c => c + ζ j * (orbit ζ j c)^2

/-- The derivative recurrence for the orbit with respect to the parameter. -/
def velocity (ζ : ℕ → ℂ) (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | j+1 => 1 + (2 * ζ j * orbit ζ j a) * velocity ζ a j

theorem hasDerivAt_orbit (ζ : ℕ → ℂ) (a : ℂ) (j : ℕ) :
    HasDerivAt (orbit ζ j) (velocity ζ a j) a := by
  induction j with
  | zero => exact hasDerivAt_id' a
  | succ j ih =>
    have hd := (hasDerivAt_id' a).fun_add ((ih.fun_pow 2).const_mul (ζ j))
    convert hd using 1
    · rfl
    · change 1 + (2 * ζ j * orbit ζ j a) * velocity ζ a j =
        1 + ζ j * ((2:ℕ) * orbit ζ j a ^ (2 - 1) * velocity ζ a j)
      norm_num
      ring

private theorem multiplier_norm (ζ : ℕ → ℂ) (a : ℂ)
    (hζ : ∀ j, ‖ζ j‖ = 1) (j : ℕ) :
    ‖2 * ζ j * orbit ζ j a‖ = 2 * ‖orbit ζ j a‖ := by
  simp [hζ]

/-- With the indicated radial bounds, every pair of different iterates has
different parameter-derivative norms. -/
theorem strictMono_norm_velocity (ζ : ℕ → ℂ) (a : ℂ)
    (hζ : ∀ j, ‖ζ j‖ = 1) (ha : (3:ℝ)/2 < ‖a‖)
    (hshell : ∀ j, (3:ℝ)/4 ≤ ‖orbit ζ j a‖) :
    StrictMono (fun j => ‖velocity ζ a j‖) := by
  apply strictMono_norm_recurrence (d := fun j => 2 * ζ j * orbit ζ j a)
  · rfl
  · intro j; rfl
  · rw [multiplier_norm ζ a hζ]
    change 3 < 2 * ‖a‖
    linarith
  · intro j
    rw [multiplier_norm ζ a hζ]
    linarith [hshell (j+1)]

/-- The derivative of the finite closing function is nonzero for every
preperiod and positive period, including preperiod zero. -/
theorem closing_deriv_ne_zero (ζ : ℕ → ℂ) (a : ℂ)
    (hζ : ∀ j, ‖ζ j‖ = 1) (ha : (3:ℝ)/2 < ‖a‖)
    (hshell : ∀ j, (3:ℝ)/4 ≤ ‖orbit ζ j a‖) (ℓ n : ℕ) (hn : 0 < n) :
    deriv (fun c => orbit ζ (ℓ+n) c - orbit ζ ℓ c) a ≠ 0 := by
  rw [((hasDerivAt_orbit ζ a (ℓ+n)).fun_sub (hasDerivAt_orbit ζ a ℓ)).deriv]
  apply sub_ne_zero.mpr
  intro heq
  have h := strictMono_norm_velocity ζ a hζ ha hshell (Nat.lt_add_of_pos_right hn : ℓ < ℓ+n)
  exact (ne_of_lt h) (congrArg norm heq).symm

end QuadraticExpansion

#print axioms QuadraticExpansion.strictMono_norm_recurrence
#print axioms QuadraticExpansion.hasDerivAt_orbit
#print axioms QuadraticExpansion.strictMono_norm_velocity
#print axioms QuadraticExpansion.closing_deriv_ne_zero
