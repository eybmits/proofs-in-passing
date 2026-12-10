module

public import Conjecture

@[expose] public section

/-! An effective lower bound for the complex parameter derivative of the
closing relation when there are at least twelve quadratic branches.
The critical value has index zero and the cycle entry has index `A+1`. -/

namespace Transversality.Rate
open Portrait QuadraticDynamics QuadraticTrapping

private theorem iterate_excess (v : ℕ → ℂ)
    (step : ∀ j, (3:ℝ)/2 * (‖v j‖-2) ≤ ‖v (j+1)‖-2) (j r : ℕ) :
    ((3:ℝ)/2)^r * (‖v j‖-2) ≤ ‖v (j+r)‖-2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      ((3:ℝ)/2)^(r+1) * (‖v j‖-2) =
          (3:ℝ)/2 * (((3:ℝ)/2)^r * (‖v j‖-2)) := by rw [pow_succ]; ring
      _ ≤ (3:ℝ)/2 * (‖v (j+r)‖-2) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ ‖v (j+r+1)‖-2 := step (j+r)

/-- In the normalization `Z 0 = id`, the closing derivative has an
explicit positive lower bound depending on the marked parameter, its
critical-value preperiod `A+1`, and its period `n`. -/
theorem closing_derivative_lower_bound {q A n : ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ}
    (hq : 12 ≤ q) (P : Marked (2*q) q a Z A n) :
    0 < (((3:ℝ)/2)^n-1) * ((3:ℝ)/2)^A * (2*‖a‖-3) ∧
      (((3:ℝ)/2)^n-1) * ((3:ℝ)/2)^A * (2*‖a‖-3) ≤
      ‖deriv (fun c => Z (A+1+n) c - Z (A+1) c) a‖ := by
  let v (j : ℕ) := deriv (Z j) a
  have h0 : Z 0 a = a := by simp [P.start]
  have hv0 : v 0 = 1 := by simp [v,P.start]
  have ht := unique_tail P.unique
  change UniqueBoundedOrbit (Step q a) (Z 0 a) (fun j => Z j a) at ht
  rw [h0] at ht
  have ha : a ≠ 0 := h0 ▸ sites_nonzero P 0
  have hab := parameter_gt_sqrt_three hq ha ht
  have hrad := orbit_norm_ge_three_quarters hq ha ht
  have hq' : 0 < q := by omega
  have hunit (j : ℕ) : ‖phase a Z j‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (phase_pow P j) hq'.ne'
  have hv (j : ℕ) : v (j+1) = 1 + (2 * phase a Z j * Z j a) * v j := by
    change deriv (Z (j+1)) a = 1 + (2 * phase a Z j * Z j a) * deriv (Z j) a
    rw [← phase_velocity hq' P (j+1),QuadraticExpansion.velocity,phase_orbit P,phase_velocity hq' P]
  have lower (j : ℕ) : 2*‖Z j a‖*‖v j‖-1 ≤ ‖v (j+1)‖ := by
    calc
      2*‖Z j a‖*‖v j‖-1 = ‖(2 * phase a Z j * Z j a) * v j‖ - ‖(1:ℂ)‖ := by
        simp [hunit]
      _ ≤ ‖(2 * phase a Z j * Z j a) * v j + 1‖ := norm_sub_le_norm_add _ _
      _ = ‖v (j+1)‖ := by rw [add_comm,← hv]
  have base : 2*‖a‖-3 ≤ ‖v 1‖-2 := by
    have h := lower 0
    rw [h0,hv0,norm_one,mul_one] at h
    linarith
  have step (j : ℕ) : (3:ℝ)/2 * (‖v j‖-2) ≤ ‖v (j+1)‖-2 := by
    have hm : (3:ℝ)/2 ≤ 2*‖Z j a‖ := by linarith [hrad j]
    linarith [mul_le_mul_of_nonneg_right hm (norm_nonneg (v j)),lower j]
  have posn : 0 < ((3:ℝ)/2)^n-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) P.period_pos.ne')
  have posa : 0 < 2*‖a‖-3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  refine ⟨by positivity,?_⟩
  have entry : ((3:ℝ)/2)^A * (2*‖a‖-3) ≤ ‖v (A+1)‖-2 := by
    apply (mul_le_mul_of_nonneg_left base (pow_nonneg (by norm_num : (0:ℝ) ≤ 3/2) A)).trans
    simpa only [Nat.add_comm 1 A] using iterate_excess v step 1 A
  have gap : (((3:ℝ)/2)^n-1)*(‖v (A+1)‖-2) ≤ ‖v (A+1+n)‖-‖v (A+1)‖ := by
    linarith [iterate_excess v step (A+1) n]
  rw [((P.differentiable (A+1+n)).hasDerivAt.fun_sub (P.differentiable (A+1)).hasDerivAt).deriv,
    mul_assoc]
  exact ((mul_le_mul_of_nonneg_left entry posn.le).trans gap).trans
    ((le_abs_self _).trans (abs_norm_sub_norm_le (v (A+1+n)) (v (A+1))))

/-- The gap has a positive absolute floor independent of the parameter,
preperiod, period and branch count in the geometric range. -/
theorem uniform_closing_derivative {q A n : ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ}
    (hq : 12 ≤ q) (P : Marked (2*q) q a Z A n) :
    Real.sqrt 3 - 3/2 < ‖deriv (fun c => Z (A+1+n) c - Z (A+1) c) a‖ := by
  have h0 : Z 0 a = a := by simp [P.start]
  have ht := unique_tail P.unique
  change UniqueBoundedOrbit (Step q a) (Z 0 a) (fun j => Z j a) at ht
  rw [h0] at ht
  have hab := parameter_gt_sqrt_three hq (h0 ▸ sites_nonzero P 0) ht
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero P.period_pos.ne'
  have ha : 0 ≤ 2*‖a‖-3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  have hn : (1:ℝ)/2 ≤ ((3:ℝ)/2)^n-1 := by
    rw [hk,pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3/2) (n := k)]
  have hf : (1:ℝ)/2 ≤ (((3:ℝ)/2)^n-1)*((3:ℝ)/2)^A := by
    simpa using mul_le_mul hn (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3/2) (n := A))
      (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ ((3:ℝ)/2)^n-1)
  have h := (mul_le_mul_of_nonneg_right hf ha).trans (closing_derivative_lower_bound hq P).2
  linarith

end Transversality.Rate

#print axioms Transversality.Rate.closing_derivative_lower_bound

#print axioms Transversality.Rate.uniform_closing_derivative
