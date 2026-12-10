module

public import LargeOrder
public import Portrait
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! A concrete nonvacuous example in the previously open `(p,q)=(6,3)`
case, with preperiod three from the critical value and period one. -/
namespace Transversality.ThreeBranches
open QuadraticTrapping QuadraticDynamics

private def x₁ (c : ℝ) := c + c^2
private def x₂ (c : ℝ) := c + (x₁ c)^2
private def H (c : ℝ) := c + (x₂ c)^2 + x₂ c

private theorem root_in_interval : ∃ a : ℝ, -(19/10) < a ∧ a < -(189/100) ∧ H a = 0 := by
  have cont : Continuous H := by unfold H x₂ x₁; fun_prop
  have left : 0 < H (-(19/10)) := by norm_num [H,x₂,x₁]
  have right : H (-(189/100)) < 0 := by norm_num [H,x₂,x₁]
  obtain ⟨a, ha, hr⟩ := intermediate_value_Icc' (a := -(19/10)) (b := -(189/100))
    (by norm_num) cont.continuousOn ⟨right.le, left.le⟩
  refine ⟨a, lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_, hr⟩
  · intro e; subst a; linarith
  · intro e; subst a; linarith

private def site (a : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => x₁ a
  | 2 => x₂ a
  | _+3 => -(x₂ a)

private theorem site_step {a : ℝ} (h : H a = 0) (k : ℕ) :
    site a (k+1) = a + (site a k)^2 := by
  obtain _|_|_|k := k
  · rfl
  · rfl
  · change -(x₂ a) = a + (x₂ a)^2; unfold H at h; linarith
  · change -(x₂ a) = a + (-(x₂ a))^2; unfold H at h; nlinarith

private theorem site_estimates {a : ℝ} (hl : -(19/10) < a) (hr : a < -(189/100)) :
    168/100 < x₁ a ∧ x₁ a < 172/100 ∧ 92/100 < x₂ a ∧ x₂ a < 107/100 := by
  have lo : 168/100 < x₁ a := by
    dsimp [x₁]; nlinarith [mul_self_lt_mul_self (show (0:ℝ) ≤ 189/100 by norm_num) (show (189/100:ℝ)< -a by linarith), mul_pos (show 0 < -189/100-a by linarith) (show 0 < -a+189/100-1 by linarith)]
  have hi : x₁ a < 172/100 := by
    dsimp [x₁]; nlinarith [mul_pos (show 0 < a+19/10 by linarith) (show 0 < -a+19/10-1 by linarith)]
  refine ⟨lo,hi,?_,?_⟩
  · dsimp [x₂]; nlinarith [mul_self_lt_mul_self (show (0:ℝ) ≤ 168/100 by norm_num) lo]
  · dsimp [x₂]; nlinarith [mul_self_lt_mul_self (show 0 ≤ x₁ a by linarith) hi]

/-- An orbit of the quadratic correspondence that ever leaves the disk of
radius two is unbounded, if the parameter belongs to that disk. -/
private theorem bounded_sites {q : ℕ} (hq : q ≠ 0) {a : ℂ} (ha : ‖a‖ ≤ 2)
    {z : ℕ → ℂ} (step : ∀ j, Step q a (z j) (z (j+1)))
    (bounded : ∃ B : ℝ, ∀ j, ‖z j‖ ≤ B) (k : ℕ) : ‖z k‖ ≤ 2 := by
  by_contra! h
  let δ := (‖z k‖-2)*(‖z k‖+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have grow (n : ℕ) : ‖z k‖ + n*δ ≤ ‖z (k+n)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (0:ℝ) ≤ (n:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
      have hm : ‖z k‖ ≤ ‖z (k+n)‖ := by linarith
      have hs := norm_sub_le (z (k+n+1)) a
      rw [step_norm hq (step (k+n))] at hs
      have hp := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ ‖z (k+n)‖+‖z k‖-1 by linarith)
      rw [← Nat.add_assoc]
      push_cast
      dsimp [δ] at *
      nlinarith
  obtain ⟨B,hB⟩ := bounded
  obtain ⟨n,hn⟩ := exists_nat_gt ((B-‖z k‖)/δ)
  have := (div_lt_iff₀ hδ).mp hn
  linarith [grow n,hB (k+n)]

/-- Every nonreal alternative from the specified real itinerary escapes immediately. -/
private theorem only_real_step {a x : ℝ} {w : ℂ} (ha : a < -(189/100))
    (hx : (92/100:ℝ) < |x|) (hw : Step 3 (a:ℂ) (x:ℂ) w) (hb : ‖w‖ ≤ 2) :
    w = (a+x^2 : ℝ) := by
  let t := w - (a:ℂ)
  have ht : t^3 = ((x^2:ℝ):ℂ)^3 := by
    simpa [t,Step,←pow_mul] using hw
  by_contra hne
  have hd : t - ((x^2:ℝ):ℂ) ≠ 0 := by
    intro eq
    apply hne
    push_cast
    change w - (a:ℂ) - (x^2:ℝ) = 0 at eq
    push_cast at eq; linear_combination eq
  have fac : (t-((x^2:ℝ):ℂ))*(t^2+t*((x^2:ℝ):ℂ)+((x^2:ℝ):ℂ)^2)=0 := by
    linear_combination ht
  have quad := (mul_eq_zero.mp fac).resolve_left hd
  have er := congrArg Complex.re quad
  have ei := congrArg Complex.im quad
  simp [pow_two,Complex.mul_re,Complex.mul_im] at er ei
  have hxx : (92/100:ℝ)^2 < x^2 := by nlinarith [sq_abs x,mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 92/100) hx]
  have him : t.im ≠ 0 := by
    intro hh; rw [hh] at er
    nlinarith [sq_nonneg (t.re + x^2/2),sq_pos_of_pos (show 0 < x^2 by linarith)]
  have hprod : t.im*(2*t.re+x^2) = 0 := by linear_combination ei
  have hre := (mul_eq_zero.mp hprod).resolve_left him
  have ht_norm := step_norm (q := 3) (by decide) hw
  have hrs : t.re^2+t.im^2 = (x^2)^2 := by
    have hh := Complex.sq_norm t
    change ‖t‖ = ‖(x : ℂ)‖ ^2 at ht_norm
    simpa [ht_norm,Complex.normSq_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,pow_two,mul_comm] using hh.symm
  have wr : w.re = a + t.re := by simp [t]
  have wi : w.im = t.im := by simp [t]
  have hs := Complex.sq_norm w
  rw [Complex.normSq_apply,wr,wi] at hs
  nlinarith [sq_nonneg (x^2),mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 189/100)
    (show (189/100:ℝ)< -a by linarith),mul_lt_mul_of_pos_right (show (189/100:ℝ)< -a by linarith)
    (by linarith : 0 < x^2),sq_nonneg (‖w‖),mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2+‖w‖ by positivity),
    mul_eq_zero_of_left hre (-a)]

/-- There really is a `(6,3)` Misiurewicz parameter of critical-value
preperiod three and period one in the stated real interval. -/
theorem three_branch_witness : ∃ a : ℝ, -(19/10) < a ∧ a < -(189/100) ∧
    Portrait.Marked 6 3 (a : ℂ) (QuadraticExpansion.orbit (fun _ => 1)) 2 1 := by
  obtain ⟨a,hl,hr,root⟩ := root_in_interval
  obtain ⟨lo,hi,low,high⟩ := site_estimates hl hr
  have mag (j : ℕ) : 92/100 < |site a j| ∧ |site a j| ≤ 2 := by
    obtain _|_|_|k := j
    · change 92/100 < |a| ∧ |a| ≤ 2; rw [abs_of_neg (by linarith : a < 0)]; constructor <;> linarith
    · change 92/100 < |x₁ a| ∧ |x₁ a| ≤ 2; rw [abs_of_pos (by linarith : 0 < x₁ a)]; constructor <;> linarith
    · change 92/100 < |x₂ a| ∧ |x₂ a| ≤ 2; rw [abs_of_pos (by linarith : 0 < x₂ a)]; constructor <;> linarith
    · change 92/100 < |-(x₂ a)| ∧ |-(x₂ a)| ≤ 2; rw [abs_neg,abs_of_pos (by linarith : 0 < x₂ a)]; constructor <;> linarith
  let Z := QuadraticExpansion.orbit (fun _ => (1:ℂ))
  have he (j : ℕ) : Z j (a:ℂ) = (site a j : ℝ) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (a:ℂ) + 1*(Z j a)^2 = _
      rw [site_step root,ih]; push_cast; ring
  have hu : UniqueBoundedOrbit (Step 3 (a:ℂ)) 0 (prepend 0 (fun j => (site a j : ℂ))) := by
    constructor
    · refine ⟨rfl,?_,2,?_⟩
      · intro j; cases j with
        | zero => simp [prepend,site,Step]
        | succ j =>
          change (((site a (j+1) : ℝ) : ℂ) - (a:ℂ))^3 = ((site a j : ℂ))^(2*3)
          rw [site_step root]; push_cast; ring
      · intro j; cases j with
        | zero => norm_num [prepend]
        | succ j => simpa [prepend,Complex.norm_real,Real.norm_eq_abs] using (mag j).2
    · intro w hw
      have bound (j : ℕ) : ‖w j‖ ≤ 2 := bounded_sites (by decide : 3 ≠ 0)
        (by simpa [site,Complex.norm_real,Real.norm_eq_abs] using (mag 0).2) hw.step hw.bound j
      have agree (j : ℕ) : w (j+1) = (site a j : ℂ) := by
        induction j with
        | zero =>
          have h := hw.step 0
          change (w 1 - (a:ℂ))^3 = (w 0)^(2*3) at h
          rw [hw.start] at h; norm_num at h
          exact sub_eq_zero.mp h
        | succ j ih =>
          have h := hw.step (j+1)
          rw [ih] at h
          simpa only [site_step root j] using only_real_step hr (mag j).1 h (bound (j+1+1))
      funext j; cases j with
      | zero => exact hw.start
      | succ j => exact agree j
  refine ⟨a,hl,hr,?_⟩
  refine ⟨rfl, fun j => (QuadraticExpansion.hasDerivAt_orbit _ _ j).differentiableAt,
    ?_, ?_, by decide, ?_, ?_⟩
  · intro j; apply Filter.Eventually.of_forall; intro c
    simp [QuadraticExpansion.orbit,←pow_mul]
  · change UniqueBoundedOrbit (Step 3 (a:ℂ)) 0 (prepend 0 (fun j => Z j (a:ℂ)))
    simpa only [he] using hu
  · intro j hj; change Z (j+1) (a:ℂ) = Z j (a:ℂ)
    rw [he,he,show j=(j-3)+3 by omega]
    rfl
  · change Z 2 (a:ℂ) ≠ Z 3 (a:ℂ)
    rw [he,he]; norm_cast
    change x₂ a ≠ -(x₂ a); linarith

#print axioms three_branch_witness
end Transversality.ThreeBranches
