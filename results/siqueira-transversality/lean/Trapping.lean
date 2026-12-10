module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section

/-! # A trapping annulus for the quadratic root correspondence -/
noncomputable section
namespace QuadraticTrapping

open Real Complex

/-- The unit complex number with the specified real argument. -/
def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem phase_pi : phase Real.pi = -1 := Complex.exp_pi_mul_I
theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

/-- Every translate of a real lattice contains a point within half a mesh of any target. -/
theorem nearest_grid (d x h : ℝ) (hh : 0 < h) :
    ∃ k : ℤ, |d + k * h - x| ≤ h / 2 := by
  let k := ⌊(x-d)/h + 1/2⌋
  have lo : (k : ℝ) ≤ (x-d)/h + 1/2 := Int.floor_le _
  have hi : (x-d)/h + 1/2 < (k : ℝ)+1 := Int.lt_floor_add_one _
  have e : (x-d)/h*h = x-d := div_mul_cancel₀ _ (ne_of_gt hh)
  refine ⟨k, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith [mul_lt_mul_of_pos_right hi hh]
  · nlinarith [mul_le_mul_of_nonneg_right lo hh.le]

theorem norm_phase_sub_phase_le (x y : ℝ) :
    ‖phase x - phase y‖ ≤ |x-y| := by
  have e : phase x - phase y = (phase (x-y)-1) * phase y := by
    rw [sub_mul, ← phase_add]; simp
  rw [e, norm_mul, norm_phase, mul_one]
  simpa [phase, mul_comm, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y))

/-- The modulus of the translated rotating point. -/
def radial (A t θ : ℝ) : ℝ := ‖(A : ℂ) * phase θ - (t : ℂ)‖

theorem radial_nonneg (A t θ : ℝ) : 0 ≤ radial A t θ := norm_nonneg _

theorem radial_zero (A t : ℝ) : radial A t 0 = |A-t| := by
  simp [radial, ← Complex.ofReal_sub, Real.norm_eq_abs]

theorem radial_pi (A t : ℝ) (hA : 0 ≤ A) (ht : 0 ≤ t) :
    radial A t Real.pi = A+t := by
  have e : (A:ℂ)*(-1)-(t:ℂ) = -((A+t:ℝ):ℂ) := by push_cast; ring
  rw [radial, phase_pi, e, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg hA ht)]

theorem radial_continuous (A t : ℝ) : Continuous (radial A t) := by
  unfold radial phase; fun_prop

theorem radial_lipschitz (A t x y : ℝ) (hA : 0 ≤ A) :
    |radial A t x - radial A t y| ≤ A * |x-y| := by
  unfold radial
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hA]
  exact mul_le_mul_of_nonneg_left (norm_phase_sub_phase_le _ _) hA

theorem radial_sq (A t θ : ℝ) :
    (radial A t θ)^2 = A^2+t^2-2*A*t*Real.cos θ := by
  simp only [radial, Complex.sq_norm, Complex.normSq_sub, map_mul, Complex.normSq_ofReal,
    ← Complex.sq_norm (phase θ), norm_phase, one_pow, mul_one]
  simp [phase, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  ring

theorem radial_sq_chord (A t θ : ℝ) :
    (radial A t θ)^2 = (A-t)^2 + A*t*‖phase θ - 1‖^2 := by
  have e := radial_sq 1 1 θ
  simp only [radial, Complex.ofReal_one, one_mul, one_pow] at e
  rw [radial_sq, e]; ring

/-- The angular estimate, simultaneously for every orientation of the regular grid. -/
theorem shell_grid (q : ℕ) (hq : 12 ≤ q) (A t d : ℝ)
    (hA : Real.sqrt 3 < A) (hA' : A ≤ 2)
    (ht : 9/16 ≤ t) (ht' : t ≤ 121/36) :
    ∃ k : ℤ, 3/4 ≤ radial A t (d + k*(2*Real.pi/q)) ∧
      radial A t (d+k*(2*Real.pi/q)) ≤ 11/6 := by
  have hq' : (12:ℝ) ≤ q := by exact_mod_cast hq
  have qp : (0:ℝ) < q := by linarith
  have spi : (0:ℝ) < Real.pi := Real.pi_pos
  have hstep : 0 < 2*Real.pi/(q:ℝ) := by positivity
  have hs : (2*Real.pi/(q:ℝ))/2 ≤ Real.pi/12 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hq' spi.le]
  have hp := Real.pi_lt_d2
  have root : 17/10 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  have Ap : 0 ≤ A := by linarith
  by_cases hmin : radial A t 0 ≤ 31/24
  · have htop : 31/24 ≤ radial A t Real.pi := by
      rw [radial_pi A t Ap (by linarith)]; linarith
    obtain ⟨x, _, hxval⟩ :=
      intermediate_value_Icc spi.le (radial_continuous A t).continuousOn ⟨hmin,htop⟩
    obtain ⟨k,hk⟩ := nearest_grid d x _ hstep
    refine ⟨k, ?_⟩
    have bd := (radial_lipschitz A t _ x Ap).trans
      (mul_le_mul_of_nonneg_left (hk.trans hs) Ap)
    rw [hxval] at bd
    have small : A * (Real.pi/12) < 13/24 := by
      nlinarith [mul_le_mul_of_nonneg_right hA' (show 0 ≤ Real.pi/12 by positivity)]
    exact ⟨by linarith [(abs_le.mp bd).1], by linarith [(abs_le.mp bd).2]⟩
  · obtain ⟨k,hk⟩ := nearest_grid d 0 _ hstep
    simp only [sub_zero] at hk
    let θ : ℝ := d + k*(2*Real.pi/q)
    have hθ : |θ| ≤ Real.pi/12 := hk.trans hs
    have hchord : ‖phase θ-1‖ ≤ Real.pi/12 := by
      have hh := norm_phase_sub_phase_le θ 0
      simpa using hh.trans (by simpa using hθ)
    have low : |A-t| ≤ radial A t θ := by
      have hn := abs_norm_sub_norm_le ((A:ℂ)*phase θ) (t:ℂ)
      simpa [radial, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Ap,
        abs_of_nonneg (show 0 ≤ t by linarith)] using hn
    rw [radial_zero] at hmin
    have hat : |A-t| ≤ 5/3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have xbd : (A-t)^2 ≤ (5/3:ℝ)^2 := (sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5/3)]))
    have cb : ‖phase θ-1‖^2 ≤ (21/80:ℝ)^2 := by
      apply sq_le_sq'; · linarith [norm_nonneg (phase θ-1)]
      · linarith
    have hAt : A*t ≤ 2*(121/36) := mul_le_mul hA' ht' (by linarith) (by norm_num)
    have err := mul_le_mul hAt cb (sq_nonneg ‖phase θ-1‖) (by norm_num)
    have sq := radial_sq_chord A t θ
    refine ⟨k, by linarith, ?_⟩
    change radial A t θ ≤ 11/6
    nlinarith [radial_nonneg A t θ]


/-- The actual algebraic correspondence, with no angular parameterization assumed. -/
def Step (q : ℕ) (a z w : ℂ) : Prop := (w - a)^q = z^(2*q)

theorem step_norm {q : ℕ} (hq : q ≠ 0) {a z w : ℂ} (h : Step q a z w) :
    ‖w-a‖ = ‖z‖^2 := by
  apply (pow_left_inj₀ (norm_nonneg _) (sq_nonneg _) hq).mp
  simpa [Step, norm_pow, pow_mul] using congrArg (fun x : ℂ => ‖x‖) h

theorem phase_grid_pow (q : ℕ) (hq : q ≠ 0) (k : ℤ) :
    phase ((k:ℝ)*(2*Real.pi/q))^q = 1 := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  have e : (q:ℂ)*((↑((k:ℝ)*(2*Real.pi/q)) : ℂ)*Complex.I) =
      (k:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    field_simp
  rw [e, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

theorem grid_step {q : ℕ} (hq : q ≠ 0) (a z : ℂ) (k : ℤ) :
    Step q a z (a + phase ((k:ℝ)*(2*Real.pi/q))*z^2) := by
  unfold Step
  rw [add_sub_cancel_left, mul_pow, phase_grid_pow _ hq, one_mul, pow_mul]

/-- Rotate a candidate into radial coordinates; the integer grid is unchanged by reversal. -/
theorem norm_candidate (a u : ℂ) (s : ℝ) :
    ‖a + phase (-s)*u‖ =
      radial ‖a‖ ‖u‖ (Complex.arg a - Complex.arg u + Real.pi + s) := by
  have polar (v : ℂ) : (‖v‖:ℂ)*phase (Complex.arg v) = v :=
    Complex.norm_mul_exp_arg_mul_I v
  have e : phase (Complex.arg u - s) * phase (Complex.arg a - Complex.arg u + Real.pi + s) =
      -phase (Complex.arg a) := by
    rw [← phase_add, show Complex.arg u-s+(Complex.arg a-Complex.arg u+Real.pi+s) =
      Complex.arg a+Real.pi by ring, phase_add, phase_pi, mul_neg_one]
  have f : phase (-s)*u = (‖u‖:ℂ)*phase (Complex.arg u-s) := by
    conv_lhs => rw [← polar u]
    rw [sub_eq_add_neg, phase_add]
    ring
  have fac : a + phase (-s)*u =
      -phase (Complex.arg u-s) *
       ((‖a‖:ℂ)*phase (Complex.arg a-Complex.arg u+Real.pi+s)-(‖u‖:ℂ)) := by
    rw [f]
    linear_combination (‖a‖:ℂ)*e - polar a
  rw [fac, norm_mul, norm_neg, norm_phase, one_mul]
  rfl

theorem shell_successor {q : ℕ} (hq : 12 ≤ q) {a z : ℂ}
    (hA : Real.sqrt 3 < ‖a‖) (hA' : ‖a‖ ≤ 2)
    (hz : 3/4 ≤ ‖z‖) (hz' : ‖z‖ ≤ 11/6) :
    ∃ w, Step q a z w ∧ 3/4 ≤ ‖w‖ ∧ ‖w‖ ≤ 11/6 := by
  obtain ⟨k, hlo, hhi⟩ := shell_grid q hq ‖a‖ ‖z^2‖
    (Complex.arg a - Complex.arg (z^2) + Real.pi) hA hA'
    (by rw [norm_pow]; nlinarith [sq_nonneg (‖z‖-3/4)])
    (by rw [norm_pow]; nlinarith [mul_self_le_mul_self (norm_nonneg z) hz'])
  let s : ℝ := (k : ℝ)*(2*Real.pi/q)
  refine ⟨a + phase (-s)*z^2, ?_, ?_⟩
  · simpa [s] using grid_step (q := q) (by omega) a z (-k)
  · rw [norm_candidate]; exact ⟨hlo,hhi⟩


/-- For a small parameter the closed disk has two admissible small successors from every
nonzero point, and at least one successor at zero. -/
theorem disk_successors {q : ℕ} (hq : 12 ≤ q) {a z : ℂ}
    (hA : ‖a‖ ≤ Real.sqrt 3) (hz : ‖z‖ ≤ ‖a‖) :
    ∃ w v, Step q a z w ∧ ‖w‖ ≤ ‖a‖ ∧ Step q a z v ∧ ‖v‖ ≤ ‖a‖ ∧
      (z ≠ 0 → w ≠ v) := by
  let h : ℝ := 2*Real.pi/q
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq' : (12:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < h := by dsimp [h]; positivity
  have hm : h ≤ Real.pi/6 := by
    dsimp [h]; field_simp; nlinarith [mul_le_mul_of_nonneg_left hq' Real.pi_pos.le]
  let d := Complex.arg a - Complex.arg (z^2) + Real.pi
  obtain ⟨k, hk⟩ := nearest_grid d (-h/2) h hp
  let s : ℝ := k*h
  have hb₁ : |d+s| ≤ h := by rcases abs_le.mp hk with ⟨lo,hi⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb₂ : |d+(s+h)| ≤ h := by rcases abs_le.mp hk with ⟨lo,hi⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have bd (x : ℝ) (hx : |d+x| ≤ h) :
      ‖a+phase (-x)*z^2‖ ≤ ‖a‖ := by
    rw [norm_candidate]
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (d+x))
      (show Real.pi/6 ≤ Real.pi by linarith [Real.pi_pos]) (hx.trans hm)
    rw [Real.cos_abs, Real.cos_pi_div_six] at hc
    have hu : ‖z^2‖ ≤ ‖a‖ * Real.sqrt 3 := by
      rw [norm_pow, sq]
      exact mul_le_mul hz (hz.trans hA) (norm_nonneg _) (norm_nonneg _)
    have hu' : ‖z^2‖ ≤ 2*‖a‖*Real.cos (d+x) := by
      nlinarith [mul_le_mul_of_nonneg_left hc (norm_nonneg a)]
    have u := radial_sq ‖a‖ ‖z^2‖ (d+x)
    change radial ‖a‖ ‖z^2‖ (d+x) ≤ ‖a‖
    nlinarith [mul_le_mul_of_nonneg_right hu' (norm_nonneg (z^2)), norm_nonneg a]
  have ne : phase (-h) ≠ 1 := by
    intro eq
    have hi := congrArg Complex.im eq
    have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
    change (Complex.exp (↑(-h:ℝ) * Complex.I)).im = (1:ℂ).im at hi
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.one_im] at hi
    linarith
  refine ⟨a+phase (-s)*z^2, a+phase (-(s+h))*z^2, ?_, bd s hb₁, ?_, bd (s+h) hb₂, ?_⟩
  · simpa [s,h] using grid_step (q := q) (by omega) a z (-k)
  · have eq : (((-(k+1):ℤ):ℝ)*(2*Real.pi/q)) = -(s+h) := by
      dsimp [s,h]; push_cast; ring
    rw [← eq]; exact grid_step (q := q) (by omega) a z (-(k+1))
  · intro hn eq
    have he := mul_right_cancel₀ (pow_ne_zero 2 hn) (add_left_cancel eq)
    rw [neg_add, phase_add] at he
    have hph : phase (-s) ≠ 0 := Complex.exp_ne_zero _
    exact ne ((mul_right_eq_self₀.mp he.symm).resolve_right hph)


/-- The escape estimate for any bounded critical-value orbit. -/
theorem parameter_le_two {q : ℕ} (hq : q ≠ 0) {a : ℂ} (z : ℕ → ℂ) (z0 : z 0 = a)
    (step : ∀ n, Step q a (z n) (z (n+1)))
    (bounded : ∃ B : ℝ, ∀ n, ‖z n‖ ≤ B) : ‖a‖ ≤ 2 := by
  by_contra! hA
  let δ := ‖a‖*(‖a‖-2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have grow : ∀ n : ℕ, ‖a‖ + n*δ ≤ ‖z n‖ := by
    intro n; induction n with
    | zero => simp [z0]
    | succ n ih =>
      have hbase : ‖a‖ ≤ ‖z n‖ := by
        have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
        nlinarith [mul_nonneg hn hδ.le]
      have hstep := norm_sub_le (z (n+1)) a
      rw [step_norm hq (step n)] at hstep
      have hh := mul_nonneg (sub_nonneg.mpr hbase)
        (show 0 ≤ ‖z n‖+‖a‖-1 by linarith)
      push_cast
      dsimp [δ] at *
      nlinarith
  obtain ⟨B,hB⟩ := bounded
  obtain ⟨n,hn⟩ := exists_nat_gt ((B-‖a‖)/δ)
  have bad := (div_lt_iff₀ hδ).mp hn
  linarith [grow n, hB n]

#print axioms shell_successor
#print axioms disk_successors
#print axioms parameter_le_two
end QuadraticTrapping
