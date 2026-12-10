module

public import BoundedOrbit
public import Trapping

@[expose] public section

/-! Transversality for the quadratic root correspondence with at least twelve
branches. A single bounded marking of the critical orbit forces radial bounds
for every marked point, and hence strict growth of parameter derivatives. -/

namespace QuadraticDynamics

open QuadraticTrapping QuadraticExpansion

/-- In the small parameter disk, two different first successors admit bounded
continuations. Thus a nonzero parameter with a unique bounded orbit lies outside. -/
theorem parameter_gt_sqrt_three {q : ℕ} (hq : 12 ≤ q) {a : ℂ} (ha : a ≠ 0)
    {z : ℕ → ℂ} (hu : UniqueBoundedOrbit (Step q a) a z) :
    Real.sqrt 3 < ‖a‖ := by
  by_contra! hsmall
  let S (x : ℂ) := ‖x‖ ≤ ‖a‖
  have viable (x : ℂ) (hx : S x) : ∃ t, Step q a x t ∧ S t := by
    obtain ⟨w,_,hw,hS,_⟩ := disk_successors hq hsmall hx
    exact ⟨w,hw,hS⟩
  have bound : ∃ B : ℝ, ∀ x, S x → ‖x‖ ≤ B := ⟨‖a‖, fun _ h => h⟩
  obtain ⟨w,v,hw,hwB,hv,hvB,hne⟩ := disk_successors (a := a) (z := a) hq hsmall le_rfl
  have hw' : Step q a (z 0) w := by simpa only [hu.1.start] using hw
  have hv' : Step q a (z 0) v := by simpa only [hu.1.start] using hv
  exact hne ha ((forced_successor hu 0 hw' hwB viable bound).trans
    (forced_successor hu 0 hv' hvB viable bound).symm)

/-- Every point on the unique bounded critical-value orbit stays above the
inner radius, even if some points exceed the outer radius of the annulus. -/
theorem orbit_norm_ge_three_quarters {q : ℕ} (hq : 12 ≤ q) {a : ℂ} (ha : a ≠ 0)
    {z : ℕ → ℂ} (hu : UniqueBoundedOrbit (Step q a) a z) :
    ∀ j, (3:ℝ)/4 ≤ ‖z j‖ := by
  have hA := parameter_gt_sqrt_three hq ha hu
  have hA' := parameter_le_two (q := q) (by omega) z hu.1.start hu.1.step hu.1.bound
  let S (x : ℂ) := (3:ℝ)/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 11/6
  have viable (x : ℂ) (hx : S x) : ∃ t, Step q a x t ∧ S t :=
    shell_successor hq hA hA' hx.1 hx.2
  have bound : ∃ B : ℝ, ∀ x, S x → ‖x‖ ≤ B := ⟨11/6, fun _ h => h.2⟩
  intro j
  induction j with
  | zero =>
    rw [hu.1.start]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  | succ j ih =>
    by_contra! hlow
    have hsq := norm_sub_le (z (j+1)) a
    rw [step_norm (q := q) (by omega) (hu.1.step j)] at hsq
    have hhigh : ‖z j‖ ≤ 11/6 := by nlinarith [sq_nonneg (‖z j‖-11/6)]
    obtain ⟨w,hw,hS⟩ := viable (z j) ⟨ih,hhigh⟩
    have heq := forced_successor hu j hw hS viable bound
    exact (not_lt_of_ge hS.1) (heq ▸ hlow)

/-- Sequence beginning with the critical point, followed by its critical
value and subsequent marked branch iterates. -/
def criticalOrbit (ζ : ℕ → ℂ) (a : ℂ) : ℕ → ℂ :=
  prepend 0 (fun j => orbit ζ j a)

/-- Large-order transversality from the algebraic step relation and uniqueness
of the marked bounded orbit of zero. It applies at every nonzero parameter
satisfying uniqueness, for arbitrary preperiod and positive period. -/
theorem large_order_transversality {q : ℕ} (hq : 12 ≤ q)
    (ζ : ℕ → ℂ) (a : ℂ) (ha : a ≠ 0) (hζ : ∀ j, ζ j ^ q = 1)
    (hu : UniqueBoundedOrbit (Step q a) 0 (criticalOrbit ζ a))
    (ℓ n : ℕ) (hn : 0 < n) :
    deriv (fun c => orbit ζ (ℓ+n) c - orbit ζ ℓ c) a ≠ 0 := by
  have hv : UniqueBoundedOrbit (Step q a) a (fun j => orbit ζ j a) := unique_tail hu
  have hA := parameter_gt_sqrt_three hq ha hv
  have hζnorm (j : ℕ) : ‖ζ j‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (show q ≠ 0 by omega)).mp
    rw [← norm_pow, hζ, norm_one]
  apply closing_deriv_ne_zero ζ a hζnorm _ (orbit_norm_ge_three_quarters hq ha hv) ℓ n hn
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]

end QuadraticDynamics

#print axioms QuadraticDynamics.parameter_gt_sqrt_three
#print axioms QuadraticDynamics.orbit_norm_ge_three_quarters
#print axioms QuadraticDynamics.large_order_transversality
