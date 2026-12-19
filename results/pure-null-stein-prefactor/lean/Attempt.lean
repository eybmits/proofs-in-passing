import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
Finite-dimensional optimality for rank-one asymmetric hypothesis testing.

The matrix argument is fully internal to this file. For any positive semidefinite
alternative S, nonzero pure vector u and T > 0, 'resolvent_optimal' constructs
v = (I + T S)⁻¹u, computes its rank-one test's acceptance and cost, and proves
optimality over every complex effect attaining at least that acceptance.

No assumption about the spectrum or normalization is needed for this part. The
second part works with finite spectral data. 'Law.eventual_exact' proves
the unique threshold exists for all sufficiently large tensor powers and
the associated projector is globally optimal at any fixed requested power.

'Law.relative_prefactor' then proves the relative asymptotic for the actual
infimum assuming two first-order moment limits and bounds at a second probe.
'Law.harmonic_upper' and 'Law.harmonic_sandwich' prove the finite inequalities
comparing the earlier harmonic converse with optimal testing.

'Parity.qubit_prefactor' and 'Parity.qubit_separated' prove actual matrix
asymptotics for both parities in the qubit example. 'Parity.residual_no_limit'
then proves that the testing divergence after subtracting the entropy and
half-log terms has no real limit. This concrete proof has no hypotheses
about asymptotic moments, continuity of phases or probability estimates.

For general laws the phase formulas, distributional estimates and limit
classifications are in the written proofs.
-/

open Matrix
open scoped ComplexOrder MatrixOrder
namespace PureNullStein

/-- The measured acceptance differs from the smoothed step 2A-B by (A-B)^2/B. -/
theorem acceptance_split {A B : ℝ} (hb : 0 < B) :
    A ^ 2 / B = (2 * A - B) + (A - B) ^ 2 / B := by
  field_simp
  ring

/-- If a test meets target A²/B and satisfies the supporting line,
its cost is at least the resolvent test's cost. -/
theorem optimality_from_line {A B T α β : ℝ} (ha : 0 < A) (hb : 0 < B) (ht : 0 < T)
    (feasible : A ^ 2 / B ≤ α) (line : α ≤ A + T * A * β) :
    (A - B) / (T * B) ≤ β := by
  have v := (div_le_iff₀ hb).mp (feasible.trans line)
  apply (div_le_iff₀ (mul_pos ht hb)).mpr
  apply le_of_mul_le_mul_left _ ha
  linarith only [v]

/-- Moment derivatives and a strict moment determinant force a decreasing
ratio. The numerator is B² times the derivative of A²/B. -/
theorem derivative_sign {A B C L : ℝ} (ha : 0 < A) (hl : 0 < L)
    (strict : B ^ 2 < A * C) :
    2 * A * (-L * (A - B)) * B - A ^ 2 * (-2 * L * (B - C)) < 0 := by
  have h := mul_neg_of_pos_of_neg (mul_pos (mul_pos two_pos hl) ha)
    (sub_neg.mpr strict)
  linarith only [h]

#print axioms acceptance_split
#print axioms optimality_from_line
#print axioms derivative_sign


variable {ι : Type*} [Fintype ι] {M S : Matrix ι ι ℂ}

/-- Cauchy–Schwarz for a semidefinite form, including its singular directions.
The completion of squares follows Mathlib's PosDef.star_dotProduct_mulVec_mul_le
with an extra zero case using PosSemidef.dotProduct_mulVec_zero_iff. -/
theorem semidefinite_cs (hm : M.PosSemidef) (x y : ι → ℂ) :
    star (star x ⬝ᵥ M *ᵥ y) * (star x ⬝ᵥ M *ᵥ y) ≤
      (star x ⬝ᵥ M *ᵥ x) * (star y ⬝ᵥ M *ᵥ y) := by
  rcases (hm.dotProduct_mulVec_nonneg y).eq_or_lt with hy | hy
  · have hy' := hm.dotProduct_mulVec_zero_iff.mp hy.symm
    simp [hy']
  · have h := hm.dotProduct_mulVec_nonneg
      ((star y ⬝ᵥ M *ᵥ y) • x - star (star x ⬝ᵥ M *ᵥ y) • y)
    refine le_of_mul_le_mul_left (sub_nonneg.mp (h.trans_eq ?_)) hy
    simp [hm.isHermitian.star_dotProduct_mulVec_comm, mulVec_sub, mulVec_smul]
    ring

/-- The rank-one matrix |Mu><Mu| is below <u,Mu> M. -/
theorem image_dominated (hm : M.PosSemidef) (u : ι → ℂ) :
    ((star u ⬝ᵥ M *ᵥ u) • M -
      vecMulVec (M *ᵥ u) (star (M *ᵥ u))).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    ((hm.smul (hm.dotProduct_mulVec_nonneg u)).isHermitian.sub
      (posSemidef_vecMulVec_self_star _).isHermitian)
  intro x
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, op_smul_eq_mul,
    star_mulVec, hm.isHermitian.eq, ← dotProduct_mulVec, sub_nonneg]
  have h := semidefinite_cs hm u x
  rw [hm.isHermitian.star_dotProduct_mulVec_comm] at h
  exact h

variable [DecidableEq ι]

theorem trace_positive_product (hs : S.PosSemidef) (hm : M.PosSemidef) :
    0 ≤ (S * M).trace := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hs.nonneg
  rw [star_eq_conjTranspose, trace_mul_cycle, trace_mul_cycle]
  exact (hm.mul_mul_conjTranspose_same B).trace_nonneg

theorem cost_image_le (hs : S.PosSemidef) (hm : M.PosSemidef) (u : ι → ℂ) :
    star (M *ᵥ u) ⬝ᵥ S *ᵥ (M *ᵥ u) ≤
      (star u ⬝ᵥ M *ᵥ u) * (S * M).trace := by
  have h := trace_positive_product hs (image_dominated hm u)
  rw [Matrix.mul_sub, Matrix.mul_smul, mul_vecMulVec, trace_sub, trace_smul,
    trace_vecMulVec, smul_eq_mul, dotProduct_comm (S *ᵥ M *ᵥ u), sub_nonneg] at h
  exact h

theorem effect_image_le (hm : M.PosSemidef) (hi : (1 - M).PosSemidef) (u : ι → ℂ) :
    star (M *ᵥ u) ⬝ᵥ (M *ᵥ u) ≤ star u ⬝ᵥ M *ᵥ u := by
  have hu := add_nonneg (hm.dotProduct_mulVec_nonneg (u - M *ᵥ u))
    (hi.dotProduct_mulVec_nonneg (M *ᵥ u))
  apply sub_nonneg.mp
  apply hu.trans_eq
  simp only [sub_mulVec, one_mulVec, mulVec_sub, star_sub, dotProduct_sub, sub_dotProduct]
  rw [star_mulVec, hm.isHermitian.eq, ← dotProduct_mulVec, ← dotProduct_mulVec]
  ring

#print axioms semidefinite_cs
#print axioms image_dominated
#print axioms trace_positive_product
#print axioms cost_image_le
#print axioms effect_image_le

/-- The supporting inequality holds against arbitrary complex effects. -/
theorem supporting_line (hs : S.PosSemidef) (hm : M.PosSemidef)
    (hi : (1 - M).PosSemidef) {T : ℂ} (ht : 0 ≤ T) {u v : ι → ℂ}
    (hv : (1 + T • S) *ᵥ v = u) :
    star u ⬝ᵥ M *ᵥ u ≤ (star v ⬝ᵥ u) + T * (star v ⬝ᵥ u) * (S * M).trace := by
  have hq : (1 + T • S).PosSemidef := .add .one (hs.smul ht)
  have ha := hq.dotProduct_mulVec_nonneg v
  rw [hv] at ha
  rcases (hm.dotProduct_mulVec_nonneg u).eq_or_lt with hz | hz
  · rw [← hz]
    exact add_nonneg ha (mul_nonneg (mul_nonneg ht ha) (trace_positive_product hs hm))
  · apply le_of_mul_le_mul_left _ hz
    have cs := semidefinite_cs hq (M *ᵥ u) v
    rw [hv, Matrix.star_dotProduct (M *ᵥ u) u, hm.isHermitian.star_dotProduct_mulVec_comm,
      hm.isHermitian.star_dotProduct_mulVec_comm] at cs
    refine cs.trans ?_
    have upper := add_le_add (effect_image_le hm hi u)
      (mul_le_mul_of_nonneg_left (cost_image_le hs hm u) ht)
    rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right upper ha).trans_eq (by ring)

/-- Rank-one effect constructed from a resolvent vector of squared norm B. -/
noncomputable def projector (v : ι → ℂ) (B : ℝ) : Matrix ι ι ℂ :=
  ((B⁻¹ : ℝ) : ℂ) • vecMulVec v (star v)

theorem projector_effect {v : ι → ℂ} {B : ℝ} (hb : 0 < B) (norm : star v ⬝ᵥ v = (B : ℂ)) :
    (projector v B).PosSemidef ∧ (1 - projector v B).PosSemidef := by
  have hbinv := Complex.zero_le_real.mpr (inv_nonneg.mpr hb.le)
  refine ⟨(posSemidef_vecMulVec_self_star v).smul hbinv, ?_⟩
  have h := image_dominated (M := 1) .one v
  rw [one_mulVec, norm] at h
  have hp := h.smul hbinv
  rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hb.ne',
    Complex.ofReal_one, one_smul] at hp
  exact hp

#print axioms supporting_line
#print axioms projector_effect

omit [DecidableEq ι] in
theorem projector_accept {u v : ι → ℂ} {A B : ℝ} (ha : star v ⬝ᵥ u = (A : ℂ)) :
    star u ⬝ᵥ (projector v B) *ᵥ u = ((A ^ 2 / B : ℝ) : ℂ) := by
  rw [projector, smul_mulVec, vecMulVec_mulVec, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, op_smul_eq_mul, Matrix.star_dotProduct u v, ha,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_inv]
  ring

theorem projector_cost {u v : ι → ℂ} {A B T : ℝ} (ht : 0 < T)
    (hv : (1 + (T : ℂ) • S) *ᵥ v = u)
    (ha : star v ⬝ᵥ u = (A : ℂ)) (hb : star v ⬝ᵥ v = (B : ℂ)) :
    (S * projector v B).trace = (((A - B) / (T * B) : ℝ) : ℂ) := by
  have hh : star v ⬝ᵥ (1 + (T : ℂ) • S) *ᵥ v = (A : ℂ) := by rw [hv, ha]
  rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hb] at hh
  have hK : star v ⬝ᵥ S *ᵥ v = ((A - B : ℝ) : ℂ) / (T : ℂ) := by
    rw [Complex.ofReal_sub, eq_div_iff (Complex.ofReal_ne_zero.mpr ht.ne'), mul_comm,
      eq_sub_iff_add_eq, add_comm]
    exact hh
  rw [projector, Matrix.mul_smul, mul_vecMulVec, trace_smul, trace_vecMulVec,
    smul_eq_mul, dotProduct_comm (S *ᵥ v), hK, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_inv]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

def Effect (M : Matrix ι ι ℂ) : Prop := M.PosSemidef ∧ (1 - M).PosSemidef

noncomputable def power (u : ι → ℂ) (M : Matrix ι ι ℂ) : ℝ :=
  (star u ⬝ᵥ M *ᵥ u).re

noncomputable def cost (S M : Matrix ι ι ℂ) : ℝ := (S * M).trace.re

/-- Finite-dimensional optimality at the threshold's own power.
The admissible competitors are all complex effects, with no restriction
to commuting, rank-one or diagonal tests. -/
theorem optimal_at_threshold (hs : S.PosSemidef) {T A B : ℝ} (ht : 0 < T)
    (ha : 0 < A) (hb : 0 < B) {u v : ι → ℂ}
    (hv : (1 + (T : ℂ) • S) *ᵥ v = u)
    (hA : star v ⬝ᵥ u = (A : ℂ)) (hB : star v ⬝ᵥ v = (B : ℂ)) :
    Effect (projector v B) ∧ power u (projector v B) = A ^ 2 / B ∧
    cost S (projector v B) = (A - B) / (T * B) ∧
    ∀ M : Matrix ι ι ℂ, Effect M → A ^ 2 / B ≤ power u M →
      cost S (projector v B) ≤ cost S M := by
  refine ⟨projector_effect hb hB, ?_, ?_, ?_⟩
  · rw [power, projector_accept hA, Complex.ofReal_re]
  · rw [cost, projector_cost ht hv hA hB, Complex.ofReal_re]
  · intro M hm feasible
    have line := supporting_line hs hm.1 hm.2 (Complex.zero_le_real.mpr ht.le) hv
    rw [hA] at line
    have h := (Complex.le_def.mp line).1
    rw [Complex.add_re, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    rw [cost, projector_cost ht hv hA hB, Complex.ofReal_re]
    exact optimality_from_line ha hb ht feasible h

/-- Existence of the optimizing test for each positive multiplier,
with its explicit vector and both moments constructed internally. -/
theorem resolvent_optimal (hs : S.PosSemidef) (u : ι → ℂ) (hu : u ≠ 0)
    {T : ℝ} (ht : 0 < T) :
    let v := (1 + (T : ℂ) • S)⁻¹ *ᵥ u
    let A := (star v ⬝ᵥ u).re
    let B := (star v ⬝ᵥ v).re
    0 < A ∧ 0 < B ∧ Effect (projector v B) ∧
    power u (projector v B) = A ^ 2 / B ∧
    cost S (projector v B) = (A - B) / (T * B) ∧
    ∀ M : Matrix ι ι ℂ, Effect M → A ^ 2 / B ≤ power u M →
      cost S (projector v B) ≤ cost S M := by
  let Q : Matrix ι ι ℂ := 1 + (T : ℂ) • S
  let v := Q⁻¹ *ᵥ u
  have hq : Q.PosDef := PosDef.one.add_posSemidef (hs.smul (Complex.zero_le_real.mpr ht.le))
  have hv : Q *ᵥ v = u := by
    rw [show v = Q⁻¹ *ᵥ u from rfl, mulVec_mulVec,
      mul_nonsing_inv Q (Q.isUnit_iff_isUnit_det.mp hq.isUnit), one_mulVec]
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz, mulVec_zero] at hv
    exact hu hv.symm
  have ha := hq.dotProduct_mulVec_pos hv0
  rw [hv] at ha
  have hb : 0 < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.mpr hv0
  have hA := Complex.eq_re_of_ofReal_le (r := 0) ha.le
  have hB := Complex.eq_re_of_ofReal_le (r := 0) hb.le
  have a := Complex.zero_lt_real.mp (ha.trans_eq hA)
  have b := Complex.zero_lt_real.mp (hb.trans_eq hB)
  exact ⟨a, b, optimal_at_threshold hs ht a b hv hA hB⟩

#print axioms projector_accept
#print axioms projector_cost
#print axioms optimal_at_threshold
#print axioms resolvent_optimal
end PureNullStein

open Filter Set
namespace PureNullStein
variable {ι : Type*} [Fintype ι]


/-- The strict variance inequality with arbitrary nonnegative weights. -/
theorem weighted_strict (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (diff : ∃ i j, 0 < w i ∧ 0 < w j ∧ f i ≠ f j) :
    (∑ i, w i * f i) ^ 2 < (∑ i, w i) * (∑ i, w i * f i ^ 2) := by
  obtain ⟨i, j, hi, hj, hij⟩ := diff
  have hn (a b : ι) : 0 ≤ w a * w b * (f a - f b) ^ 2 :=
    mul_nonneg (mul_nonneg (hw a) (hw b)) (sq_nonneg _)
  have hp : 0 < ∑ a, ∑ b, w a * w b * (f a - f b) ^ 2 := by
    refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => hn a b)
      ⟨i, Finset.mem_univ _, ?_⟩
    exact Finset.sum_pos' (fun b _ => hn i b)
      ⟨j, Finset.mem_univ _, mul_pos (mul_pos hi hj) (sq_pos_of_ne_zero (sub_ne_zero.mpr hij))⟩
  have id (a b : ι) : w a * w b * (f a - f b) ^ 2 =
      (w a * f a ^ 2) * w b + w a * (w b * f b ^ 2)
        - (2 * (w a * f a)) * (w b * f b) := by ring
  simp only [id, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at hp
  linarith only [hp]

/-- A finite spectral law with at least two distinct eigenvalues
having positive probability. Zero-probability indices are allowed. -/
structure Law (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  eig : ι → ℝ
  nonneg : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  positive : ∀ i, 0 < eig i
  varies : ∃ i j, 0 < w i ∧ 0 < w j ∧ eig i ≠ eig j

noncomputable def kernel (a r : ℝ) : ℝ := (r + (1 - r) * a)⁻¹

theorem denom_pos {a r : ℝ} (ha : 0 < a) (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < r + (1 - r) * a := by
  rcases hr.2.eq_or_lt with he | h
  · rw [he]
    simp
  · exact add_pos_of_nonneg_of_pos hr.1 (mul_pos (sub_pos.mpr h) ha)

theorem kernel_deriv {a r : ℝ} (ha : 0 < a) (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (kernel a) ((kernel a r - kernel a r ^ 2) / (1 - r)) r := by
  have hd := denom_pos ha (Ioo_subset_Icc_self hr)
  have hz : 0 < 1 - r := sub_pos.mpr hr.2
  have h := (hasDerivAt_id' r).add (((hasDerivAt_id' r).const_sub 1).mul_const a)
  have hh := h.inv hd.ne'
  convert! hh using 1
  simp only [kernel, Pi.add_apply]
  field_simp
  ring

namespace Law
variable (P : Law ι)

noncomputable def moment (j : ℕ) (r : ℝ) : ℝ :=
  ∑ i, P.w i * kernel (P.eig i) r ^ j

noncomputable def ratio (r : ℝ) : ℝ := (P.moment 1 r) ^ 2 / P.moment 2 r

theorem kernel_pos (i : ι) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < kernel (P.eig i) r := inv_pos.mpr (denom_pos (P.positive i) hr)

theorem moment_pos (j : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 < P.moment j r := by
  obtain ⟨i, _, hi, _, _⟩ := P.varies
  exact Finset.sum_pos' (fun k _ => mul_nonneg (P.nonneg k) (pow_nonneg
    (P.kernel_pos k hr).le _)) ⟨i, Finset.mem_univ _, mul_pos hi (pow_pos (P.kernel_pos i hr) j)⟩

theorem moment_continuous (j : ℕ) : ContinuousOn (P.moment j) (Icc 0 1) := by
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_const.mul
  apply ContinuousOn.pow
  apply ContinuousOn.inv₀
  · exact continuousOn_id.add ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
  · intro r hr
    exact (denom_pos (P.positive i) hr).ne'

theorem ratio_continuous : ContinuousOn P.ratio (Icc 0 1) :=
  ((P.moment_continuous 1).pow 2).div (P.moment_continuous 2)
    (fun _ hr => (P.moment_pos 2 hr).ne')

theorem moment_deriv (j : ℕ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (P.moment (j + 1))
      (((j : ℝ) + 1) * (P.moment (j + 1) r - P.moment (j + 2) r) / (1 - r)) r := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    ((kernel_deriv (P.positive i) hr).fun_pow (j + 1)).const_mul (P.w i))
  convert! h using 1
  simp only [moment, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
  ring

#print axioms weighted_strict
#print axioms denom_pos
#print axioms kernel_deriv
#print axioms kernel_pos
#print axioms moment_pos
#print axioms moment_continuous
#print axioms ratio_continuous
#print axioms moment_deriv

theorem kernel_inj {r : ℝ} (hr : r < 1) : Function.Injective (fun a => kernel a r) := by
  intro a b hab
  simp only [kernel, _root_.inv_inj] at hab
  exact mul_left_cancel₀ (sub_pos.mpr hr).ne' (add_left_cancel hab)

theorem moment_strict {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    P.moment 2 r ^ 2 < P.moment 1 r * P.moment 3 r := by
  have hk (i : ι) := P.kernel_pos i (Ico_subset_Icc_self hr)
  obtain ⟨i, j, hi, hj, hij⟩ := P.varies
  have h := weighted_strict (fun k => P.w k * kernel (P.eig k) r)
    (fun k => kernel (P.eig k) r) (fun k => mul_nonneg (P.nonneg k) (hk k).le)
    ⟨i, j, mul_pos hi (hk i), mul_pos hj (hk j), (kernel_inj hr.2).ne hij⟩
  simpa only [moment, pow_one, pow_two, pow_succ _ 2, mul_assoc] using h

theorem ratio_strict : StrictMonoOn P.ratio (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) P.ratio_continuous ?_
  intro r hr
  rw [interior_Icc] at hr
  have h1 := P.moment_pos 1 (Ioo_subset_Icc_self hr)
  have h2 := P.moment_pos 2 (Ioo_subset_Icc_self hr)
  have h3 := P.moment_strict (Ioo_subset_Ico_self hr)
  have hd := ((P.moment_deriv 0 hr).fun_pow 2).fun_div (P.moment_deriv 1 hr) h2.ne'
  have hz : 0 < 1 - r := sub_pos.mpr hr.2
  rw [show P.ratio = (fun t => P.moment (0 + 1) t ^ 2 / P.moment (1 + 1) t) from rfl, hd.deriv]
  norm_num
  apply div_pos _ (pow_pos h2 2)
  have hpos := mul_pos h1 (sub_pos.mpr h3)
  field_simp
  linarith only [hpos]

theorem ratio_one : P.ratio 1 = 1 := by simp [ratio, moment, kernel, P.mass]

theorem unique_threshold {p : ℝ} (hp : P.ratio 0 < p) (hp1 : p < 1) :
    ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧ P.ratio r = p := by
  have h1 : p < P.ratio 1 := P.ratio_one.symm ▸ hp1
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc zero_le_one P.ratio_continuous
    (show p ∈ Icc (P.ratio 0) (P.ratio 1) from ⟨hp.le, h1.le⟩)
  have h0r : 0 < r := hr.1.lt_of_ne (by intro he; rw [← he] at h; exact hp.ne h)
  have hr1 : r < 1 := hr.2.lt_of_ne (by intro he; rw [he] at h; exact h1.ne h.symm)
  refine ⟨r, ⟨⟨h0r, hr1⟩, h⟩, ?_⟩
  intro t ht
  exact P.ratio_strict.injOn (Ioo_subset_Icc_self ht.1) hr (ht.2.trans h.symm)

#print axioms kernel_inj
#print axioms moment_strict
#print axioms ratio_strict
#print axioms ratio_one
#print axioms unique_threshold

theorem initial_positive : 0 < P.ratio 0 := by
  have hr : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  exact div_pos (pow_pos (P.moment_pos 1 hr) 2) (P.moment_pos 2 hr)

theorem initial_lt_one : P.ratio 0 < 1 := by
  rw [← P.ratio_one]
  exact P.ratio_strict (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one

/-- Tensor powers in the spectral basis. -/
noncomputable def iid (n : ℕ) (hn : 0 < n) : Law (Fin n → ι) where
  w x := ∏ k, P.w (x k)
  eig x := ∏ k, P.eig (x k)
  nonneg x := Finset.prod_nonneg (fun _ _ => P.nonneg _)
  mass := by rw [← Fintype.sum_pow, P.mass, one_pow]
  positive x := Finset.prod_pos (fun _ _ => P.positive _)
  varies := by
    obtain ⟨i, j, hi, hj, hij⟩ := P.varies
    refine ⟨fun _ => i, fun _ => j, ?_⟩
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ⟨pow_pos hi n, pow_pos hj n,
      fun h => hij ((pow_left_inj₀ (P.positive i).le (P.positive j).le hn.ne').mp h)⟩

theorem iid_moment_zero (n : ℕ) (hn : 0 < n) (k : ℕ) :
    (P.iid n hn).moment k 0 = (P.moment k 0) ^ n := by
  simp only [moment, iid, kernel, sub_zero, one_mul, zero_add]
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_inv_distrib]

theorem iid_initial (n : ℕ) (hn : 0 < n) :
    (P.iid n hn).ratio 0 = (P.ratio 0) ^ n := by
  rw [ratio, iid_moment_zero, iid_moment_zero, ratio, div_pow, pow_right_comm]

/-- For every fixed acceptance target in (0,1), there is an exact,
unique interior threshold for all sufficiently large tensor powers. -/
theorem eventual_unique {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ hn : 0 < n, ∃! r : ℝ, r ∈ Ioo (0 : ℝ) 1 ∧
        (P.iid n hn).ratio r = p := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one P.initial_positive.le P.initial_lt_one
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds hp)] with n hn h
  refine ⟨hn, (P.iid n hn).unique_threshold ?_ hp1⟩
  rw [iid_initial]
  exact h

#print axioms initial_positive
#print axioms initial_lt_one
#print axioms iid_moment_zero
#print axioms iid_initial
#print axioms eventual_unique

/-- The probability of each spectral coordinate is its squared amplitude. -/
def Realizes (u : ι → ℂ) : Prop := ∀ i, star (u i) * u i = (P.w i : ℂ)

noncomputable def tensorVector (u : ι → ℂ) (n : ℕ) (x : Fin n → ι) : ℂ := ∏ k, u (x k)

theorem tensor_realizes {u : ι → ℂ} (hu : P.Realizes u) (n : ℕ) (hn : 0 < n) :
    (P.iid n hn).Realizes (tensorVector u n) := by
  intro x
  unfold Realizes at hu
  simp only [tensorVector, iid, star_prod, ← Finset.prod_mul_distrib, hu, Complex.ofReal_prod]

noncomputable def filtered (u : ι → ℂ) (r : ℝ) (i : ι) : ℂ :=
  ((r * kernel (P.eig i) r : ℝ) : ℂ) * u i

noncomputable def first (r : ℝ) := r * P.moment 1 r

noncomputable def second (r : ℝ) := r ^ 2 * P.moment 2 r

noncomputable def multiplier (r : ℝ) := (1 - r) / r

noncomputable def candidate (u : ι → ℂ) (r : ℝ) :=
  projector (P.filtered u r) (P.second r)

noncomputable def optimum (r : ℝ) :=
  (P.first r - P.second r) / (multiplier r * P.second r)

theorem overlap_first {u : ι → ℂ} (hu : P.Realizes u) (r : ℝ) :
    star (P.filtered u r) ⬝ᵥ u = (P.first r : ℂ) := by
  rw [dotProduct, first, moment, Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change star (((r * kernel (P.eig i) r : ℝ) : ℂ) * u i) * u i = _
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_mul, ← hu i, Complex.star_def, pow_one]
  ac_rfl

theorem overlap_second {u : ι → ℂ} (hu : P.Realizes u) (r : ℝ) :
    star (P.filtered u r) ⬝ᵥ P.filtered u r = (P.second r : ℂ) := by
  rw [dotProduct, second, moment, Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change star (((r * kernel (P.eig i) r : ℝ) : ℂ) * u i) *
    (((r * kernel (P.eig i) r : ℝ) : ℂ) * u i) = _
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_mul, ← hu i, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.star_def]
  simp only [pow_two]
  ac_rfl

theorem ratio_scaling {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    P.first r ^ 2 / P.second r = P.ratio r := by
  have hr0 := hr.1.ne'
  rw [first, second, ratio, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hr0)

variable [DecidableEq ι]

noncomputable def alternative : Matrix ι ι ℂ := Matrix.diagonal (fun i => (P.eig i : ℂ))

theorem alternative_psd : P.alternative.PosSemidef :=
  PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (P.positive i).le)

theorem resolvent_eq (u : ι → ℂ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (1 + (multiplier r : ℂ) • P.alternative) *ᵥ P.filtered u r = u := by
  rw [add_mulVec, one_mulVec, smul_mulVec]
  ext i : 1
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, alternative, mulVec_diagonal, filtered]
  have hid : (1 + multiplier r * P.eig i) * (r * kernel (P.eig i) r) = 1 := by
    have hr0 := hr.1
    have hd := denom_pos (P.positive i) (Ioo_subset_Icc_self hr)
    rw [multiplier, kernel]
    field_simp
  have hc := congrArg Complex.ofReal hid
  simp only [Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_mul] at hc
  rw [Complex.ofReal_mul]
  calc
    _ = (1 + (multiplier r : ℂ) * (P.eig i : ℂ)) *
        ((r : ℂ) * (kernel (P.eig i) r : ℂ)) * u i := by simp only [add_mul, one_mul, mul_assoc]
    _ = _ := by rw [hc, one_mul]

theorem matched_optimizer {u : ι → ℂ} (hu : P.Realizes u) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Effect (P.candidate u r) ∧ power u (P.candidate u r) = P.ratio r ∧
    cost P.alternative (P.candidate u r) = P.optimum r ∧
    ∀ M : Matrix ι ι ℂ, Effect M → P.ratio r ≤ power u M →
      P.optimum r ≤ cost P.alternative M := by
  have ht : 0 < multiplier r := div_pos (sub_pos.mpr hr.2) hr.1
  have ha : 0 < P.first r := mul_pos hr.1 (P.moment_pos 1 (Ioo_subset_Icc_self hr))
  have hb : 0 < P.second r := mul_pos (pow_pos hr.1 2)
    (P.moment_pos 2 (Ioo_subset_Icc_self hr))
  obtain ⟨he, hp, hc, hopt⟩ := optimal_at_threshold P.alternative_psd ht ha hb
    (P.resolvent_eq u hr) (P.overlap_first hu r) (P.overlap_second hu r)
  rw [P.ratio_scaling hr] at hp hopt
  rw [hc] at hopt
  exact ⟨he, hp, hc, hopt⟩

/-- At every fixed power in (0,1), all sufficiently large tensor powers
have a unique exact threshold whose candidate achieves the global minimum. -/
theorem eventual_exact {u : ι → ℂ} (hu : P.Realizes u) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ hn : 0 < n, ∃! r : ℝ,
      let D := P.iid n hn
      let x := tensorVector u n
      r ∈ Ioo (0 : ℝ) 1 ∧ D.ratio r = p ∧ Effect (D.candidate x r) ∧
      power x (D.candidate x r) = p ∧ cost D.alternative (D.candidate x r) = D.optimum r ∧
      ∀ M, Effect M → p ≤ power x M → D.optimum r ≤ cost D.alternative M := by
  filter_upwards [P.eventual_unique hp hp1] with n hn
  obtain ⟨hpos, r, ⟨hr, hval⟩, huniq⟩ := hn
  obtain ⟨he, hpower, hcost, hopt⟩ := (P.iid n hpos).matched_optimizer
    (P.tensor_realizes hu n hpos) hr
  rw [hval] at hpower hopt
  exact ⟨hpos, r, ⟨hr, hval, he, hpower, hcost, hopt⟩,
    fun t ht => huniq t ⟨ht.1, ht.2.1⟩⟩

#print axioms tensor_realizes
#print axioms overlap_first
#print axioms overlap_second
#print axioms ratio_scaling
#print axioms alternative_psd
#print axioms resolvent_eq
#print axioms matched_optimizer
#print axioms eventual_exact
end Law
end PureNullStein

namespace PureNullStein
open scoped Topology


/-- Two trial tests suffice to bound the optimum x. Here T, A, b, R
are the central trial multiplier, overlap, cost and power. The second test
has cost l and power at least p+e. The exact optimizer at power p
has supporting slope m. -/
theorem two_thresholds {p e T C A b l R x m : ℝ} (he : 0 < e)
    (ht : 0 < T) (hc : 0 < C) (ha : 0 < A) (hx : 0 ≤ x) (hm : 0 < m)
    (lower : p ≤ A + T * A * x) (center : m * (x - b) ≤ p - R)
    (left : e ≤ m * (l - x)) (cheap : T * l ≤ C * e) :
    (p - A) / A ≤ T * x ∧ T * x ≤ T * b + C * |p - R| := by
  constructor
  · apply (div_le_iff₀ ha).mpr
    linarith only [lower]
  · have hm0 : e ≤ m * l := left.trans
      (mul_le_mul_of_nonneg_left (sub_le_self l hx) hm.le)
    have hbound : T ≤ m * C := by
      apply le_of_mul_le_mul_right _ he
      calc
        T * e ≤ T * (m * l) := mul_le_mul_of_nonneg_left hm0 ht.le
        _ = m * (T * l) := by ring
        _ ≤ m * (C * e) := mul_le_mul_of_nonneg_left cheap hm.le
        _ = m * C * e := by ring
    rcases le_total x b with h | h
    · exact (mul_le_mul_of_nonneg_left h ht.le).trans (le_add_of_nonneg_right
        (mul_nonneg hc.le (abs_nonneg _)))
    · have h1 := mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr h)
      have h2 := mul_le_mul_of_nonneg_left (center.trans (le_abs_self _)) hc.le
      linarith only [h1, h2]

/-- From two scalar moment limits and the preceding sandwich to the
relative asymptotic of the optimal type-II probability. -/
theorem asymptotic_transfer {p C : ℝ} (hp : 0 < p) {A K e Z : ℕ → ℝ}
    (he : ∀ᶠ n in atTop, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hf : Tendsto (fun n => (p - A n) / e n) atTop (𝓝 1))
    (hk : Tendsto (fun n => K n / e n) atTop (𝓝 1))
    (bounds : ∀ᶠ n in atTop,
      (p - A n) / A n ≤ Z n ∧
      Z n ≤ K n / (A n - K n) + C * |p - (A n) ^ 2 / (A n - K n)|) :
    Tendsto (fun n => p * Z n / e n) atTop (𝓝 1) := by
  have hc : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
  have ha : Tendsto A atTop (𝓝 p) := by
    have h : Tendsto (fun n => p - (p - A n) / e n * e n) atTop (𝓝 p) := by
      simpa using hc.sub (hf.mul he0)
    refine h.congr' ?_
    filter_upwards [he] with n hn
    rw [div_mul_cancel₀ _ hn.ne', sub_sub_cancel]
  have hk0 : Tendsto K atTop (𝓝 0) := by
    have h : Tendsto (fun n => K n / e n * e n) atTop (𝓝 0) := by
      simpa using hk.mul he0
    refine h.congr' ?_
    filter_upwards [he] with n hn
    rw [div_mul_cancel₀ _ hn.ne']
  have hb : Tendsto (fun n => A n - K n) atTop (𝓝 p) := by simpa using ha.sub hk0
  have hbpos := hb.eventually (lt_mem_nhds hp)
  have hrem : Tendsto (fun n => |p - (A n) ^ 2 / (A n - K n)| / e n) atTop (𝓝 0) := by
    have h : Tendsto (fun n => |(p - A n) / e n - K n / e n -
        K n / e n * K n / (A n - K n)|) atTop (𝓝 0) := by
      simpa using ((hf.sub hk).sub ((hk.mul hk0).div hb hp.ne')).abs
    refine h.congr' ?_
    filter_upwards [he, hbpos] with n hn hbn
    rw [← abs_of_pos hn, ← abs_div, abs_of_pos hn]
    congr 1
    field_simp
    ring
  have hlow : Tendsto (fun n => p * ((p - A n) / e n) / A n) atTop (𝓝 1) := by
    simpa [hp.ne'] using! (hc.mul hf).div ha hp.ne'
  have hupp : Tendsto (fun n => p * (K n / e n) / (A n - K n) +
      (p * C) * (|p - (A n) ^ 2 / (A n - K n)| / e n)) atTop (𝓝 1) := by
    simpa [hp.ne'] using ((hc.mul hk).div hb hp.ne').add (hrem.const_mul (p * C))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp
  · filter_upwards [he, bounds] with n hn hn'
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn'.1 hp.le) hn.le
    exact le_trans (le_of_eq (by ring)) h
  · filter_upwards [he, bounds] with n hn hn'
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn'.2 hp.le) hn.le
    exact h.trans_eq (by ring)

#print axioms two_thresholds
#print axioms asymptotic_transfer

namespace Law
variable {ι : Type*} [Fintype ι] (P : Law ι)

theorem multiplier_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < multiplier r := div_pos (sub_pos.mpr hr.2) hr.1

theorem first_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < P.first r := mul_pos hr.1 (P.moment_pos 1 (Ioo_subset_Icc_self hr))

theorem second_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < P.second r := mul_pos (pow_pos hr.1 2) (P.moment_pos 2 (Ioo_subset_Icc_self hr))

theorem supporting_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    P.first r + multiplier r * P.first r * P.optimum r = P.ratio r := by
  have ht := multiplier_pos hr
  have hb := P.second_pos hr
  rw [← P.ratio_scaling hr, optimum]
  field_simp
  ring

variable [DecidableEq ι]

/-- Infimum over all complex effects at the specified target. -/
noncomputable def minimum (u : ι → ℂ) (p : ℝ) : ℝ :=
  sInf {x | ∃ M, Effect M ∧ p ≤ power u M ∧ cost P.alternative M = x}

theorem minimum_eq {u : ι → ℂ} (hu : P.Realizes u) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    P.minimum u (P.ratio r) = P.optimum r := by
  obtain ⟨he, hpower, hcost, hopt⟩ := P.matched_optimizer hu hr
  apply IsLeast.csInf_eq
  refine ⟨⟨P.candidate u r, he, hpower.ge, hcost⟩, ?_⟩
  rintro x ⟨M, hm, hp, rfl⟩
  exact hopt M hm hp

theorem optimum_nonneg {u : ι → ℂ} (hu : P.Realizes u) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ P.optimum r := by
  obtain ⟨he, _, hcost, _⟩ := P.matched_optimizer hu hr
  rw [← hcost]
  exact (Complex.nonneg_iff.mp (trace_positive_product P.alternative_psd he.1)).1

theorem trial_line {u : ι → ℂ} (hu : P.Realizes u) {r c : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) :
    P.ratio c ≤ P.first r + multiplier r * P.first r * P.optimum c := by
  obtain ⟨he, hpower, hcost, _⟩ := P.matched_optimizer hu hc
  have h := supporting_line P.alternative_psd he.1 he.2
    (Complex.zero_le_real.mpr (multiplier_pos hr).le) (P.resolvent_eq u hr)
  rw [P.overlap_first hu r] at h
  have line := (Complex.le_def.mp h).1
  rw [Complex.add_re, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at line
  rw [← hpower, ← hcost]
  exact line

theorem finite_bounds {u : ι → ℂ} (hu : P.Realizes u)
    {r l p e C : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hl : l ∈ Ioo (0 : ℝ) 1)
    (hp : P.ratio 0 < p) (hp1 : p < 1) (he : 0 < e) (hc : 0 < C)
    (hleft : p + e ≤ P.ratio l) (hcheap : multiplier r * P.optimum l ≤ C * e) :
    (p - P.first r) / P.first r ≤ multiplier r * P.minimum u p ∧
    multiplier r * P.minimum u p ≤ (P.first r - P.second r) / P.second r +
        C * |p - P.first r ^ 2 / P.second r| := by
  obtain ⟨q, ⟨hq, hval⟩, _⟩ := P.unique_threshold hp hp1
  rw [← hval, P.minimum_eq hu hq, P.ratio_scaling hr]
  have low := P.trial_line hu hr hq
  have center := P.trial_line hu hq hr
  have left := P.trial_line hu hq hl
  have eql := P.supporting_eq hq
  have hh := two_thresholds (p := P.ratio q) (b := P.optimum r) (R := P.ratio r)
    he (multiplier_pos hr) hc (P.first_pos hr) (P.optimum_nonneg hu hq)
    (mul_pos (multiplier_pos hq) (P.first_pos hq)) low
    (by linarith only [center, eql]) (by linarith only [left, eql, hleft, hval]) hcheap
  have aux : multiplier r * P.optimum r = (P.first r - P.second r) / P.second r := by
    have ht := multiplier_pos hr
    have hb := P.second_pos hr
    rw [optimum]
    field_simp
  rw [aux] at hh
  exact hh

#print axioms multiplier_pos
#print axioms first_pos
#print axioms second_pos
#print axioms supporting_eq
#print axioms minimum_eq
#print axioms optimum_nonneg
#print axioms trial_line
#print axioms finite_bounds

theorem left_probe {u : ι → ℂ} (hu : P.Realizes u)
    {r l p e C : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1)
    (hp : 0 < p) (he : 0 < e) (hc : 0 < C) (hsmall : C * e < p / 2)
    (hleft : p + e ≤ P.first l) (hk : P.first l - P.second l ≤ C * e)
    (hst : multiplier r ≤ C * multiplier l) :
    p + e ≤ P.ratio l ∧ multiplier r * P.optimum l ≤ (2 * C ^ 2 / p) * e := by
  have hop := P.optimum_nonneg hu hl
  have ht := multiplier_pos hl
  have hb := P.second_pos hl
  constructor
  · rw [← P.supporting_eq hl]
    exact hleft.trans (le_add_of_nonneg_right
      (mul_nonneg (mul_pos ht (P.first_pos hl)).le hop))
  · have hpb : p / 2 ≤ P.second l := by linarith only [he, hsmall, hleft, hk]
    have hprod : multiplier l * P.optimum l * P.second l = P.first l - P.second l := by
      rw [optimum]
      field_simp
    apply le_of_mul_le_mul_right _ (half_pos hp)
    calc
      multiplier r * P.optimum l * (p / 2) ≤
          C * multiplier l * P.optimum l * P.second l :=
        mul_le_mul (mul_le_mul_of_nonneg_right hst hop) hpb (half_pos hp).le
          (mul_nonneg (mul_pos hc ht).le hop)
      _ = C * (P.first l - P.second l) := by rw [← hprod]; ring
      _ ≤ C * (C * e) := mul_le_mul_of_nonneg_left hk hc.le
      _ = (2 * C ^ 2 / p) * e * (p / 2) := by field_simp

/-- Count copies as n+1 to keep the empty product out of the model. -/
noncomputable def copies (n : ℕ) := P.iid (n + 1) (Nat.succ_pos n)

/-- Conditional asymptotic theorem. The center and a left probe are
specified by the regularized thresholds r and l. The assumptions concern
only their filter moments and relative multipliers. The conclusion is
the relative-error asymptotic for the actual infimum over complex effects.
See the accompanying README.md for the analytic inputs and choice of thresholds. -/
theorem relative_prefactor {u : ι → ℂ} (hu : P.Realizes u)
    {p C : ℝ} (hp : 0 < p) (hp1 : p < 1) (hc : 0 < C)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {r l e : ℕ → ℝ} (he : ∀ᶠ n in atTop, 0 < e n) (he0 : Tendsto e atTop (𝓝 0))
    (hf : Tendsto (fun n => (p - (P.copies (m n)).first (r n)) / e n) atTop (𝓝 1))
    (hk : Tendsto (fun n => ((P.copies (m n)).first (r n) - (P.copies (m n)).second (r n)) /
      e n) atTop (𝓝 1))
    (probes : ∀ᶠ n in atTop, r n ∈ Ioo (0 : ℝ) 1 ∧ l n ∈ Ioo (0 : ℝ) 1 ∧
      p + e n ≤ (P.copies (m n)).first (l n) ∧
      (P.copies (m n)).first (l n) - (P.copies (m n)).second (l n) ≤ C * e n ∧
      multiplier (r n) ≤ C * multiplier (l n)) :
    Tendsto (fun n => p * (multiplier (r n) *
      (P.copies (m n)).minimum (tensorVector u (m n + 1)) p) / e n) atTop (𝓝 1) := by
  refine asymptotic_transfer (C := 2 * C ^ 2 / p) hp he he0 hf hk ?_
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one P.initial_positive.le P.initial_lt_one
  have hi := ((hlim.comp (tendsto_add_atTop_nat 1)).comp hm).eventually (gt_mem_nhds hp)
  have hs := (he0.const_mul C).eventually
    (gt_mem_nhds (show C * 0 < p / 2 by rw [mul_zero]; exact half_pos hp))
  filter_upwards [he, hi, hs, probes] with n hen hin hsn hpr
  obtain ⟨hr, hl, hleft, hmass, hst⟩ := hpr
  have hinit : (P.copies (m n)).ratio 0 < p := by
    rw [copies, iid_initial]
    exact hin
  have hvec : (P.copies (m n)).Realizes (tensorVector u (m n + 1)) :=
    P.tensor_realizes hu (m n + 1) (Nat.succ_pos (m n))
  obtain ⟨hpow, hcost⟩ := (P.copies (m n)).left_probe hvec hl hp hen hc hsn hleft hmass hst
  have hpos : 0 < 2 * C ^ 2 / p := by positivity
  simpa only [sub_sub_cancel] using
    (P.copies (m n)).finite_bounds hvec hr hl hinit hp1 hen hpos hpow hcost

#print axioms left_probe
#print axioms relative_prefactor
end Law
end PureNullStein

namespace PureNullStein.Law
variable {ι : Type*} [Fintype ι] (P : Law ι)

def harmonicValues (p : ℝ) : Set ℝ :=
  {x | ∃ r ∈ Ioo (0 : ℝ) 1, (p - P.first r) / multiplier r = x}

/-- Cheng and Liu (140)–(142) in the spectral representation. -/
noncomputable def harmonic (p : ℝ) : ℝ := sSup (P.harmonicValues p)

variable [DecidableEq ι]

theorem harmonic_pointwise {u : ι → ℂ} (hu : P.Realizes u)
    {p : ℝ} (hp : 0 < p) {M : Matrix ι ι ℂ} (hm : Effect M) (hfeas : p ≤ power u M) :
    ∀ x ∈ P.harmonicValues p, x ≤ p * cost P.alternative M := by
  rintro _ ⟨r, hr, rfl⟩
  have ht := multiplier_pos hr
  have hcost : 0 ≤ cost P.alternative M :=
    (Complex.nonneg_iff.mp (trace_positive_product P.alternative_psd hm.1)).1
  apply (div_le_iff₀ ht).mpr
  rcases le_total p (P.first r) with h | h
  · exact (sub_nonpos.mpr h).trans (mul_nonneg (mul_nonneg hp.le hcost) ht.le)
  · have line := supporting_line P.alternative_psd hm.1 hm.2
      (Complex.zero_le_real.mpr ht.le) (P.resolvent_eq u hr)
    rw [P.overlap_first hu r] at line
    have hh := (Complex.le_def.mp line).1
    rw [Complex.add_re, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
    have h1 : p ≤ P.first r + multiplier r * P.first r * cost P.alternative M :=
      hfeas.trans hh
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ht.le) hcost
    linarith only [h1, h2]

theorem harmonic_upper {u : ι → ℂ} (hu : P.Realizes u)
    {p : ℝ} (hp : 0 < p) {M : Matrix ι ι ℂ} (hm : Effect M) (hfeas : p ≤ power u M) :
    P.harmonic p ≤ p * cost P.alternative M := by
  apply csSup_le _ (P.harmonic_pointwise hu hp hm hfeas)
  exact ⟨_, 1 / 2, by constructor <;> norm_num, rfl⟩

/-- At every interior exact threshold the ratio of the harmonic lower
bound to the actual minimum lies between the first moment and the power. -/
theorem harmonic_sandwich {u : ι → ℂ} (hu : P.Realizes u)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    P.first r * P.minimum u (P.ratio r) ≤ P.harmonic (P.ratio r) ∧
    P.harmonic (P.ratio r) ≤ P.ratio r * P.minimum u (P.ratio r) := by
  obtain ⟨he, hpower, hcost, _⟩ := P.matched_optimizer hu hr
  have hp : 0 < P.ratio r := by
    rw [← P.ratio_scaling hr]
    exact div_pos (pow_pos (P.first_pos hr) 2) (P.second_pos hr)
  have hbound : BddAbove (P.harmonicValues (P.ratio r)) :=
    ⟨_, P.harmonic_pointwise hu hp he hpower.ge⟩
  rw [P.minimum_eq hu hr]
  constructor
  · apply le_csSup hbound
    refine ⟨r, hr, ?_⟩
    apply (div_eq_iff (multiplier_pos hr).ne').mpr
    linarith only [P.supporting_eq hr]
  · rw [← hcost]
    exact P.harmonic_upper hu hp he hpower.ge

#print axioms harmonic_pointwise
#print axioms harmonic_upper
#print axioms harmonic_sandwich
end PureNullStein.Law

namespace PureNullStein.Parity
noncomputable section


/-- Pairing terms with a=x and a=1/x in the two phase series.
At the even center x=1 only half of the pair is used. -/
def rootTerm (r x : ℝ) : ℝ := (r * x / (1 + r * x)) ^ 2 + (r / (r + x)) ^ 2 - 1
def valueTerm (r x : ℝ) : ℝ := x / (1 + r * x) ^ 2 + x / (r + x) ^ 2
def site (u : ℝ) (n : ℕ) := u / 256 * (1 / 256 : ℝ) ^ n
def root (d u r : ℝ) := d * rootTerm r u + ∑' n : ℕ, rootTerm r (site u n)
def inverseFactor (d u r : ℝ) :=
  8 * (d * valueTerm r u + ∑' n : ℕ, valueTerm r (site u n))

theorem site_pos {u : ℝ} (hu : 0 < u) (n : ℕ) : 0 < site u n := by
  unfold site
  positivity

theorem site_sum (u : ℝ) : HasSum (site u) (u / 255) := by
  have h := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 256 by norm_num)
    (show (1 : ℝ) / 256 < 1 by norm_num)).mul_left (u / 256)
  convert! h using 1
  ring

theorem root_bounds {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    (-2 / r) * x ≤ rootTerm r x ∧ rootTerm r x ≤ r * x := by
  have hrx := mul_pos hr hx
  have hl : 1 - 2 / r * x ≤ (r / (r + x)) ^ 2 := by
    field_simp
    linarith only [mul_pos hr (sq_pos_of_pos hx), pow_pos hx 3]
  have h1 : (r / (r + x)) ^ 2 ≤ 1 := by
    exact pow_le_one₀ (by positivity) ((div_le_iff₀ (by positivity : 0 < r + x)).mpr
      (by linarith only [hx]))
  have h2 : (r * x / (1 + r * x)) ^ 2 ≤ r * x := by
    field_simp
    linarith only [hrx, sq_nonneg (r * x)]
  unfold rootTerm
  constructor
  · rw [neg_div]
    linarith only [hl, sq_nonneg (r * x / (1 + r * x))]
  · linarith only [h1, h2]

theorem value_bounds {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    0 < valueTerm r x ∧ valueTerm r x ≤ (1 + 1 / r ^ 2) * x := by
  unfold valueTerm
  constructor
  · positivity
  · have h1 : x / (1 + r * x) ^ 2 ≤ x := by
      exact div_le_self hx.le (one_le_pow₀ (le_add_of_nonneg_right (mul_pos hr hx).le))
    have h2 : x / (r + x) ^ 2 ≤ x / r ^ 2 := by
      exact div_le_div_of_nonneg_left hx.le (pow_pos hr 2)
        (pow_le_pow_left₀ hr.le (le_add_of_nonneg_right hx.le) 2)
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    exact add_le_add h1 h2

theorem root_increases {r s x : ℝ} (hr : 0 < r) (hrs : r < s) (hx : 0 < x) :
    rootTerm r x < rootTerm s x := by
  have hs := hr.trans hrs
  unfold rootTerm
  apply sub_lt_sub_right
  apply add_lt_add
  · apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_lt_mul_of_pos_right hrs hx]
  · apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_lt_mul_of_pos_right hrs hx]

theorem value_decreases {r s x : ℝ} (hr : 0 < r) (hrs : r < s) (hx : 0 < x) :
    valueTerm s x < valueTerm r x := by
  unfold valueTerm
  apply add_lt_add
  · apply div_lt_div_of_pos_left hx (by positivity)
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    exact add_lt_add_right (mul_lt_mul_of_pos_right hrs hx) _
  · apply div_lt_div_of_pos_left hx (by positivity)
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    exact add_lt_add_left hrs _

theorem root_summable {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    Summable (fun n => rootTerm r (site u n)) := by
  apply Summable.of_norm_bounded ((site_sum u).summable.mul_left (r + 2 / r))
  intro n
  have hx := site_pos hu n
  obtain ⟨hl, hh⟩ := root_bounds hr hx
  rw [Real.norm_eq_abs, abs_le]
  rw [neg_div] at hl
  constructor <;> linarith only [hl, hh, mul_pos hr hx, mul_pos (div_pos two_pos hr) hx]

theorem value_summable {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    Summable (fun n => valueTerm r (site u n)) := by
  apply Summable.of_norm_bounded ((site_sum u).summable.mul_left (1 + 1 / r ^ 2))
  intro n
  obtain ⟨hl, hh⟩ := value_bounds hr (site_pos hu n)
  rw [Real.norm_eq_abs, abs_of_pos hl]
  exact hh

#print axioms site_pos
#print axioms site_sum
#print axioms root_bounds
#print axioms value_bounds
#print axioms root_increases
#print axioms value_decreases
#print axioms root_summable
#print axioms value_summable
theorem root_lower {d r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    d * rootTerm r u + (-2 / r) * (u / 255) ≤ root d u r := by
  apply add_le_add_right
  exact hasSum_le (fun n => (root_bounds hr (site_pos hu n)).1)
    ((site_sum u).mul_left _) (root_summable hr hu).hasSum

theorem root_upper {d r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    root d u r ≤ d * rootTerm r u + r * (u / 255) := by
  apply add_le_add_right
  exact hasSum_le (fun n => (root_bounds hr (site_pos hu n)).2)
    (root_summable hr hu).hasSum ((site_sum u).mul_left _)

theorem inverse_lower {d r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    8 * (d * valueTerm r u) ≤ inverseFactor d u r := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_add_of_nonneg_right (tsum_nonneg fun n => (value_bounds hr (site_pos hu n)).1.le)

theorem inverse_upper {d r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    inverseFactor d u r ≤ 8 * (d * valueTerm r u + (1 + 1 / r ^ 2) * (u / 255)) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_right
  exact hasSum_le (fun n => (value_bounds hr (site_pos hu n)).2)
    (value_summable hr hu).hasSum ((site_sum u).mul_left _)

theorem root_strict {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    StrictMonoOn (root d u) (Ioi 0) := by
  intro r hr s hs hrs
  unfold root
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (root_increases hr hrs hu) hd)
    ((root_summable hr hu).tsum_le_tsum (fun n => (root_increases hr hrs (site_pos hu n)).le)
      (root_summable hs hu))

theorem inverse_strict {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    StrictAntiOn (inverseFactor d u) (Ioi 0) := by
  intro r hr s hs hrs
  unfold inverseFactor
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (value_decreases hr hrs hu) hd)
    ((value_summable hs hu).tsum_le_tsum (fun n => (value_decreases hr hrs (site_pos hu n)).le)
      (value_summable hr hu))

theorem continuous_term {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun r => rootTerm r x) (Icc 1 4) := by
  unfold rootTerm
  apply ContinuousOn.sub _ continuousOn_const
  apply ContinuousOn.add
  · apply ContinuousOn.pow
    apply ContinuousOn.div (continuousOn_id.mul continuousOn_const)
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr.1
    change 1 + r * x ≠ 0
    positivity
  · apply ContinuousOn.pow
    apply ContinuousOn.div continuousOn_id (continuousOn_id.add continuousOn_const)
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr.1
    change r + x ≠ 0
    positivity

theorem continuous_root (d : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousOn (root d u) (Icc 1 4) := by
  refine ContinuousOn.add (continuousOn_const.mul (continuous_term hu)) ?_
  apply continuousOn_tsum (fun n => continuous_term (site_pos hu n))
    ((site_sum u).summable.mul_left 4)
  intro n r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr.1
  have hx := site_pos hu n
  obtain ⟨hl, hh⟩ := root_bounds hr0 hx
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rw [← neg_mul]
    apply le_trans _ hl
    apply mul_le_mul_of_nonneg_right _ hx.le
    apply (le_div_iff₀ hr0).mpr
    linarith only [hr.1]
  · exact hh.trans (mul_le_mul_of_nonneg_right hr.2 hx.le)

theorem even_sign :
    root (1 / 2) 1 1 < 0 ∧ 0 < root (1 / 2) 1 3 := by
  constructor
  · exact lt_of_le_of_lt (root_upper zero_lt_one zero_lt_one) (by norm_num [rootTerm])
  · exact lt_of_lt_of_le (by norm_num [rootTerm]) (root_lower (by norm_num) zero_lt_one)

theorem odd_sign :
    root 1 (1 / 16) 3 < 0 ∧ 0 < root 1 (1 / 16) 4 := by
  constructor
  · exact lt_of_le_of_lt (root_upper (by norm_num) (by norm_num)) (by norm_num [rootTerm])
  · exact lt_of_lt_of_le (by norm_num [rootTerm]) (root_lower (by norm_num) (by norm_num))

theorem inverse_sign :
    1 / 2 < inverseFactor (1 / 2) 1 3 ∧ inverseFactor 1 (1 / 16) 3 < 1 / 2 := by
  constructor
  · have hpos : 0 < ∑' n, valueTerm 3 (site 1 n) := by
      exact (value_summable (by norm_num) zero_lt_one).tsum_pos
        (fun n => (value_bounds (by norm_num) (site_pos zero_lt_one n)).1.le)
        0 (value_bounds (by norm_num) (site_pos zero_lt_one 0)).1
    have he : 8 * (1 / 2 * valueTerm 3 1) = 1 / 2 := by norm_num [valueTerm]
    unfold inverseFactor
    linarith only [he, hpos]
  · exact lt_of_le_of_lt (inverse_upper (by norm_num) (by norm_num)) (by norm_num [valueTerm])

#print axioms root_lower
#print axioms root_upper
#print axioms inverse_lower
#print axioms inverse_upper
#print axioms root_strict
#print axioms inverse_strict
#print axioms continuous_term
#print axioms continuous_root
#print axioms even_sign
#print axioms odd_sign
#print axioms inverse_sign
/-- The summands from the analytic lattice root and inverse factor. -/
def D (r x : ℝ) : ℝ := 1 / (1 + x) - (1 + 2 * r * x) / (1 + r * x) ^ 2
def J (r x : ℝ) : ℝ := x / (1 + r * x) ^ 2

theorem pair_root {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    D r x + D r (1 / x) = rootTerm r x := by
  unfold D rootTerm
  field_simp
  ring

theorem pair_value {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    J r x + J r (1 / x) = valueTerm r x := by
  unfold J valueTerm
  field_simp
  ring

theorem exists_unique_root {d u a b : ℝ} (hd : 0 < d) (hu : 0 < u)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 4)
    (hl : root d u a < 0) (hh : 0 < root d u b) :
    ∃! r : ℝ, 0 < r ∧ root d u r = 0 := by
  have hc := (continuous_root d hu).mono (Icc_subset_Icc ha hb)
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc hab hc (show 0 ∈ Icc
    (root d u a) (root d u b) from ⟨hl.le, hh.le⟩)
  have hr0 : 0 < r := (zero_lt_one.trans_le ha).trans_le hr.1
  refine ⟨r, ⟨hr0, h⟩, ?_⟩
  intro t ht
  exact (root_strict hd hu).injOn ht.1 hr0 (ht.2.trans h.symm)

/-- Both infinite series equations have unique positive roots. -/
theorem parity_roots :
    (∃! r : ℝ, 0 < r ∧ root (1 / 2) 1 r = 0) ∧
    (∃! s : ℝ, 0 < s ∧ root 1 (1 / 16) s = 0) := by
  constructor
  · exact exists_unique_root (by norm_num) zero_lt_one le_rfl (by norm_num)
      (by norm_num) even_sign.1 even_sign.2
  · exact exists_unique_root zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      le_rfl odd_sign.1 odd_sign.2

/-- At these roots the even phase factor lies strictly below two
and the odd phase factor lies strictly above two. -/
theorem parity_separation {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (he : root (1 / 2) 1 r = 0) (ho : root 1 (1 / 16) s = 0) :
    1 / inverseFactor (1 / 2) 1 r < 2 ∧ 2 < 1 / inverseFactor 1 (1 / 16) s := by
  have h3 : 0 < (3 : ℝ) := by norm_num
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hsix : 0 < (1 / 16 : ℝ) := by norm_num
  have hr3 : r < 3 := by
    apply ((root_strict hhalf zero_lt_one).lt_iff_lt hr h3).mp
    rw [he]
    exact even_sign.2
  have h3s : 3 < s := by
    apply ((root_strict zero_lt_one hsix).lt_iff_lt h3 hs).mp
    rw [ho]
    exact odd_sign.1
  have hie := inverse_sign.1.trans (inverse_strict hhalf zero_lt_one hr h3 hr3)
  have hio := (inverse_strict zero_lt_one hsix h3 hs h3s).trans inverse_sign.2
  have ho0 : 0 < inverseFactor 1 (1 / 16) s := by
    have hpos := (value_bounds hs hsix).1
    exact lt_of_lt_of_le (by positivity) (inverse_lower hs hsix)
  constructor
  · apply (div_lt_iff₀ (hhalf.trans hie)).mpr
    linarith only [hie]
  · apply (lt_div_iff₀ ho0).mpr
    linarith only [hio]

#print axioms pair_root
#print axioms pair_value
#print axioms exists_unique_root
#print axioms parity_roots
#print axioms parity_separation
end
end PureNullStein.Parity

namespace PureNullStein.Parity
open Filter
open scoped Topology
noncomputable section

/-- Twice-center convention: for even parity d = 1/2, u = 1.
For odd parity d = 1, u = 1/16. -/
def series (d u : ℝ) (g : ℝ → ℝ) :=
  d * g u + ∑' k : ℕ, g (site u k)

def weighted (d u : ℝ) (w : ℕ → ℝ) (g : ℝ → ℝ) :=
  d * w 0 * g u + ∑' k : ℕ, w (k + 1) * g (site u k)

def lossTerm (r x : ℝ) := rootTerm r x + r * valueTerm r x
def mass (d u r : ℝ) := r * series d u (valueTerm r)

theorem loss_formula {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    lossTerm r x = 1 - 1 / (1 + r * x) - 1 / (1 + r * (1 / x)) := by
  unfold lossTerm rootTerm valueTerm
  field_simp
  ring

theorem loss_nonpos {r x : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hx : 0 < x) :
    lossTerm r x ≤ 0 := by
  rw [loss_formula hr hx]
  have h : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hx.le]

theorem loss_summable {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    Summable (fun n => lossTerm r (site u n)) :=
  (root_summable hr hu).add ((value_summable hr hu).mul_left r)

theorem weighted_tendsto {d u : ℝ} {w : ℕ → ℕ → ℝ}
    (hw : ∀ n j, |w n j| ≤ 1) (hlim : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 1))
    {g : ℝ → ℝ} (hs : Summable (fun k => g (site u k))) :
    Tendsto (fun n => weighted d u (w n) g) atTop (𝓝 (series d u g)) := by
  have hc : Tendsto (fun n => d * w n 0 * g u) atTop (𝓝 (d * g u)) := by
    simpa using ((hlim 0).const_mul d).mul_const (g u)
  let box : Set (ℕ → ℝ) := {v | ∀ i, |v i| ≤ 1}
  let tail (v : ℕ → ℝ) := ∑' j, v (j+1) * g (site u j)
  have hc' : ContinuousOn tail box := by
    refine continuousOn_tsum (fun j => (continuous_apply (j + 1)).continuousOn.mul
      continuousOn_const) hs.abs ?_
    intro j v hv
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hv (j + 1))
  have hll : Tendsto w atTop (𝓝[box] (fun _ => 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr hlim, .of_forall hw⟩
  have ht := (hc' _ (show (fun _ => (1 : ℝ)) ∈ box by intro i; simp)).tendsto.comp hll
  simpa only [Function.comp_def, tail, one_mul, weighted, series] using hc.add ht

theorem loss_series {d u r : ℝ} (hr : 0 < r) (hu : 0 < u) :
    series d u (lossTerm r) = root d u r + mass d u r := by
  unfold mass series lossTerm root
  rw [(root_summable hr hu).tsum_add ((value_summable hr hu).mul_left r), tsum_mul_left]
  ring

theorem mass_pos {d u r : ℝ} (hd : 0 < d) (hu : 0 < u) (hr : 0 < r) :
    0 < mass d u r := by
  exact mul_pos hr (add_pos_of_pos_of_nonneg (mul_pos hd (value_bounds hr hu).1)
    (tsum_nonneg fun n => (value_bounds hr (site_pos hu n)).1.le))

theorem mass_bound {d u r : ℝ} (hu : 0 < u) (hr : r ∈ Icc (1 : ℝ) 4) :
    mass d u r ≤ r * (d * valueTerm r u) + 5 * (u / 255) := by
  have hr0 := zero_lt_one.trans_le hr.1
  have h := inverse_upper (d := d) hr0 hu
  have h1 : series d u (valueTerm r) ≤ d * valueTerm r u + (1 + 1 / r ^ 2) * (u / 255) :=
    le_of_mul_le_mul_left h (by norm_num)
  have h2 : r * (1 + 1 / r ^ 2) ≤ 5 := by
    have h3 := hr.2
    have h4 : 1 / r ≤ 1 := one_div_le_one_div_of_le zero_lt_one hr.1 |>.trans_eq (by norm_num)
    rw [show r * (1 + 1 / r ^ 2) = r + 1 / r by field_simp]
    linarith only [h3, h4]
  unfold mass
  linarith only [mul_le_mul_of_nonneg_left h1 hr0.le,
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ u / 255 by positivity)]

#print axioms loss_formula
#print axioms loss_nonpos
#print axioms loss_summable
#print axioms weighted_tendsto
#print axioms loss_series
#print axioms mass_pos
#print axioms mass_bound
def Center (d u : ℝ) : Prop :=
  (d = 1 / 2 ∧ u = 1) ∨ (d = 1 ∧ u = 1 / 16)

theorem Center.pos {d u : ℝ} (h : Center d u) : 0 < d ∧ 0 < u := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

theorem Center.root_range {d u r : ℝ} (h : Center d u) (hr : 0 < r)
    (hz : root d u r = 0) : r ∈ Icc (1 : ℝ) 4 := by
  have hm := root_strict h.pos.1 h.pos.2
  have h3 : 0 < (3 : ℝ) := by norm_num
  have h4 : 0 < (4 : ℝ) := by norm_num
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hl := (hm.lt_iff_lt (show (0 : ℝ) < 1 by norm_num) hr).mp (even_sign.1.trans_eq hz.symm)
    have hh := (hm.lt_iff_lt hr h3).mp (hz.trans_lt even_sign.2)
    exact ⟨hl.le, hh.le.trans (by norm_num)⟩
  · have hl := (hm.lt_iff_lt h3 hr).mp (odd_sign.1.trans_eq hz.symm)
    have hh := (hm.lt_iff_lt hr h4).mp (hz.trans_lt odd_sign.2)
    exact ⟨(by norm_num : (1 : ℝ) ≤ 3).trans hl.le, hh.le⟩

theorem Center.mass_lt {d u r : ℝ} (h : Center d u) (hr : r ∈ Icc (1 : ℝ) 4) :
    mass d u r < 1 / 3 := by
  refine lt_of_le_of_lt (mass_bound h.pos.2 hr) ?_
  have hr0 := zero_lt_one.trans_le hr.1
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ht : r * (1 / 2 * valueTerm r 1) ≤ 1 / 4 := by
      unfold valueTerm
      rw [add_comm r 1]
      field_simp
      linarith only [sq_nonneg (r - 1)]
    linarith only [ht]
  · have hv := (value_bounds hr0 (show (0 : ℝ) < 1 / 16 by norm_num)).2
    have h5 : r * (1 + 1 / r ^ 2) ≤ 5 := by
      have h4 : 1 / r ≤ 1 := one_div_le_one_div_of_le zero_lt_one hr.1 |>.trans_eq (by norm_num)
      rw [show r * (1 + 1 / r ^ 2) = r + 1 / r by field_simp]
      linarith only [hr.2, h4]
    linarith only [mul_le_mul_of_nonneg_left hv hr0.le, h5]

theorem Center.left_loss {d u : ℝ} (h : Center d u) :
    series d u (lossTerm (1 / 32)) < -(1 / 3) := by
  have ht : (∑' j, lossTerm (1 / 32) (site u j)) ≤ 0 :=
    tsum_nonpos fun j => loss_nonpos (by norm_num) (by norm_num) (site_pos h.pos.2 j)
  apply lt_of_le_of_lt (add_le_of_nonpos_right ht)
  rw [loss_formula (by norm_num) h.pos.2]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

#print axioms Center.pos
#print axioms Center.root_range
#print axioms Center.mass_lt
#print axioms Center.left_loss
/-- For sample size 2n+b and b equal to 0 or 1 these are the
binomial masses j steps from the center divided by the central mass. -/
def weights (b n j : ℕ) :=
  ∏ k ∈ Finset.range j, (-(k : ℝ) + n) / (k + 1 + (b : ℝ) + (n : ℝ))

theorem weights_le (b n j : ℕ) : |weights b n j| ≤ 1 := by
  induction j with
  | zero => simp [weights]
  | succ j ih =>
    rw [weights, Finset.prod_range_succ, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ih).trans ?_
    have hd : 0 < (j + 1 + (b : ℝ) + (n : ℝ)) := by positivity
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
    constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) n,
      Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) j]

theorem weights_limit (b j : ℕ) : Tendsto (fun n => weights b n j) atTop (𝓝 1) := by
  induction j with
  | zero => simp [weights]
  | succ j ih =>
    have h := tendsto_add_mul_div_add_mul_atTop_nhds (-(j : ℝ)) (j + 1 + (b : ℝ))
      (1 : ℝ) one_ne_zero
    simp only [one_mul, div_one] at h
    simpa only [weights, Finset.prod_range_succ, one_mul] using ih.mul h

#print axioms weights_le
#print axioms weights_limit
/-- For a probe with multiplier r times the median multiplier,
the weighted first-moment loss tends to the paired series. -/
theorem weighted_loss {r d u : ℝ} (hu : 0 < u) (hr : 0 < r) (b : ℕ) :
    Tendsto (fun n => weighted d u (weights b n) (lossTerm r)) atTop
      (𝓝 (series d u (lossTerm r))) :=
  weighted_tendsto (weights_le b) (weights_limit b) (loss_summable hr hu)

theorem weighted_mass {r d u : ℝ} (hu : 0 < u) (hr : 0 < r) (b : ℕ) :
    Tendsto (fun n => r * weighted d u (weights b n) (valueTerm r)) atTop
      (𝓝 (mass d u r)) :=
  (weighted_tendsto (d := d) (weights_le b) (weights_limit b)
    (value_summable hr hu)).const_mul r

theorem scalar_center {r d u : ℝ} (h : Center d u) (hr : 0 < r)
    (hz : root d u r = 0) (b : ℕ) :
    Tendsto (fun n => weighted d u (weights b n) (lossTerm r)) atTop (𝓝 (mass d u r)) ∧
    Tendsto (fun n => r * weighted d u (weights b n) (valueTerm r)) atTop
      (𝓝 (mass d u r)) := by
  have hh := weighted_loss (d := d) h.pos.2 hr b
  rw [loss_series hr h.pos.2, hz, zero_add] at hh
  exact ⟨hh, weighted_mass h.pos.2 hr b⟩

/-- A fixed left probe suffices at both parities, including the error
of the weighted center correction. -/
theorem scalar_probe {r d u : ℝ} (h : Center d u) (hr : 0 < r)
    (hz : root d u r = 0) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ r ≤ C * (1 / 32) ∧ ∀ᶠ n in atTop,
      weighted d u (weights b n) (lossTerm (1 / 32)) ≤ -mass d u r ∧
      (1 / 32) * weighted d u (weights b n) (valueTerm (1 / 32)) ≤ C * mass d u r := by
  have hpos := mass_pos h.pos.1 h.pos.2 hr
  have hleft := h.left_loss.trans (neg_lt_neg (h.mass_lt (h.root_range hr hz)))
  have ht : 0 < (1 / 32 : ℝ) := by norm_num
  let C := 32 * r + 1 + mass d u (1 / 32) / mass d u r
  have hm := div_pos (mass_pos h.pos.1 h.pos.2 ht) hpos
  have hc : 0 < C := by unfold C; positivity
  have hbig : mass d u (1 / 32) < C * mass d u r := by
    unfold C
    rw [add_mul, div_mul_cancel₀ _ hpos.ne']
    exact lt_add_of_pos_left _ (by positivity)
  refine ⟨C, hc, by unfold C; linarith only [hm], ?_⟩
  have hl := (weighted_loss (d := d) h.pos.2 ht b).eventually (gt_mem_nhds hleft)
  have hk := (weighted_mass (d := d) h.pos.2 ht b).eventually (gt_mem_nhds hbig)
  filter_upwards [hl, hk] with n hn hm'
  exact ⟨le_of_lt hn, le_of_lt hm'⟩

#print axioms weighted_loss
#print axioms weighted_mass
#print axioms scalar_center
#print axioms scalar_probe
end
end PureNullStein.Parity

namespace PureNullStein.Parity
open Filter Law
open scoped Topology
noncomputable section

def trial (r t : ℝ) := 1 / (1 + r * t)

theorem trial_mem {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    trial r t ∈ Ioo (0 : ℝ) 1 := by
  unfold trial
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr
    (by linarith only [mul_pos hr ht])⟩

theorem trial_multiplier {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    multiplier (trial r t) = r * t := by
  unfold multiplier trial
  field_simp
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Law ι)

/-- Exact paired-spectral identities. m n + 1 counts the actual copies,
t n is the median multiplier, and a n is the central binomial mass. -/
def Paired (m : ℕ → ℕ) (b : ℕ) (d u : ℝ) (t a : ℕ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
    ((1 : ℝ) / 2 - (P.copies (m n)).first (trial r (t n))) / a n =
      weighted d u (weights b n) (lossTerm r) ∧
    ((P.copies (m n)).first (trial r (t n)) - (P.copies (m n)).second (trial r (t n))) /
      a n = r * weighted d u (weights b n) (valueTerm r)

#print axioms trial_mem
#print axioms trial_multiplier
/-- For either parity, the asymptotic prefactor of the actual matrix infimum
follows just from the two exact binomial identities, positive median
multipliers, and vanishing positive central binomial mass. -/
theorem parity_prefactor {ψ : ι → ℂ} (hψ : P.Realizes ψ)
    {r d u : ℝ} (h : Center d u) (hr : 0 < r) (hz : root d u r = 0)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {b : ℕ} {t a : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ha : ∀ n, 0 < a n)
    (ha0 : Tendsto a atTop (𝓝 0)) (hpair : Paired P m b d u t a) :
    Tendsto (fun n => t n * (P.copies (m n)).minimum
      (tensorVector ψ (m n + 1)) (1 / 2) / a n) atTop (𝓝 (inverseFactor d u r / 4)) := by
  let e (n : ℕ) := a n * mass d u r
  let c (n : ℕ) := trial r (t n)
  let l (n : ℕ) := trial (1 / 32) (t n)
  have hl : 0 < (1 / 32 : ℝ) := by norm_num
  have hp := mass_pos h.pos.1 h.pos.2 hr
  have he : ∀ᶠ n in atTop, 0 < e n := .of_forall fun n => mul_pos (ha n) hp
  have he0 : Tendsto e atTop (𝓝 0) := by simpa [e] using ha0.mul_const (mass d u r)
  obtain ⟨hloss, hmass⟩ := scalar_center h hr hz b
  obtain ⟨C, hc, hcmp, hprobe⟩ := scalar_probe h hr hz b
  have hf : Tendsto (fun n => (1 / 2 - (P.copies (m n)).first (c n)) / e n) atTop
      (𝓝 1) := by
    have hh := hloss.div_const (mass d u r)
    rw [div_self hp.ne'] at hh
    refine hh.congr' ?_
    filter_upwards [hpair r hr] with n hn
    rw [← hn.1, div_div]
  have hk : Tendsto (fun n => ((P.copies (m n)).first (c n) -
      (P.copies (m n)).second (c n)) / e n) atTop (𝓝 1) := by
    have hh := hmass.div_const (mass d u r)
    rw [div_self hp.ne'] at hh
    refine hh.congr' ?_
    filter_upwards [hpair r hr] with n hn
    rw [← hn.2, div_div]
  have hres := P.relative_prefactor (r := c) (l := l) hψ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hc hm he he0 hf hk
  have hgoal : Tendsto (fun n => 1 / 2 * (multiplier (c n) *
      (P.copies (m n)).minimum (tensorVector ψ (m n + 1)) (1 / 2)) / e n)
      atTop (𝓝 1) := by
    apply hres
    filter_upwards [hpair (1 / 32) hl, hprobe] with n hpair' hb
    refine ⟨trial_mem hr (ht n), trial_mem hl (ht n), ?_, ?_, ?_⟩
    · have hleft := (div_le_iff₀ (ha n)).mp (hpair'.1.trans_le hb.1)
      unfold l e
      linarith only [hleft]
    · have hleft := (div_le_iff₀ (ha n)).mp (hpair'.2.trans_le hb.2)
      unfold l e
      linarith only [hleft]
    · unfold c l
      rw [trial_multiplier hr (ht n), trial_multiplier hl (ht n), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcmp (ht n).le
  have hmpos : 0 < inverseFactor d u r := by
    have aux := (mul_pos_iff_of_pos_left hr).mp hp
    exact mul_pos (by norm_num) aux
  have hid : mass d u r = r * inverseFactor d u r / 8 := by
    unfold mass series inverseFactor
    ring
  have hh := hgoal.mul_const (inverseFactor d u r / 4)
  rw [one_mul] at hh
  refine hh.congr' (.of_forall ?_)
  intro n
  unfold c e
  rw [trial_multiplier hr (ht n), hid]
  field_simp
  ring

#print axioms parity_prefactor
end
end PureNullStein.Parity

namespace PureNullStein.Parity
open scoped Topology
noncomputable section

/-- Product words indexed by the sites of the smaller eigenvalue. -/
def word (N : ℕ) : Finset (Fin N) ≃ (Fin N → Bool) where
  toFun S i := decide (i ∈ S)
  invFun x := Finset.univ.filter (fun i => x i = true)
  left_inv S := by ext i; simp
  right_inv x := by funext i; simp

def eigen (y : Bool) : ℝ := if y then 1 / 257 else 256 / 257
def scale (N : ℕ) : ℝ := (257 / 16) ^ N
def siteArg (N k : ℕ) : ℝ := 16 ^ N * (1 / 256) ^ k
def bin (N k : ℕ) : ℝ := (1 / 2) ^ N * (N.choose k : ℝ)
def centerMass (b n : ℕ) := bin (2*n+b) (n+b)
def offset (b : ℕ) : ℝ := (1 / 16) ^ b
def half (b : ℕ) : ℝ := if b = 0 then 1 / 2 else 1

theorem word_arg {N : ℕ} (S : Finset (Fin N)) :
    scale N * (∏ i, eigen (word N S i)) = siteArg N S.card := by
  have he (i : Fin N) : (257 / 16 : ℝ) * eigen (word N S i) =
      16 * (if i ∈ S then 1 / 256 else 1) := by
    by_cases h : i ∈ S <;> norm_num [word, eigen, h]
  have hc : scale N = ∏ _i : Fin N, (257 / 16 : ℝ) := by simp [scale, div_pow]
  rw [hc, ← Finset.prod_mul_distrib]
  simp_rw [he]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
  simp [siteArg]

theorem binomial (N : ℕ) (g : ℝ → ℝ) :
    (∑ x : Fin N → Bool, (1 / 2 : ℝ)^N * g (scale N * (∏ i, eigen (x i)))) =
      ∑ k ∈ Finset.range (N+1), bin N k * g (siteArg N k) := by
  rw [← (word N).sum_comp]
  simp_rw [word_arg]
  have hp := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin N)))
    (fun k => (1 / 2 : ℝ)^N * g (siteArg N k))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hp
  rw [hp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul, bin]
  ring

theorem center_pos (b n : ℕ) : 0 < centerMass b n := by
  unfold centerMass bin
  have hc : 0 < (2*n+b).choose (n+b) := Nat.choose_pos (by omega)
  positivity

theorem count_weight (b n j : ℕ) :
    bin (2*n+b) (n+b+j) = centerMass b n * weights b n j := by
  induction j with
  | zero => simp [weights, centerMass]
  | succ j ih =>
    rw [weights] at ih
    rw [weights, Finset.prod_range_succ, ← mul_assoc, ← ih]
    by_cases h : j ≤ n
    · have hq := Nat.choose_succ_right_eq (2*n+b) (n+b+j)
      rw [show 2*n+b-(n+b+j)=n-j by omega] at hq
      have hh := congrArg (fun k : ℕ => (k : ℝ)) hq
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h, Nat.cast_one] at hh
      unfold bin
      rw [Nat.add_succ]
      field_simp
      linarith only [hh]
    · have hl : 2*n+b < n+b+j := by omega
      simp only [bin, Nat.choose_eq_zero_of_lt hl, Nat.choose_eq_zero_of_lt
        (show 2*n+b < n+b+j.succ by omega), Nat.cast_zero, mul_zero, zero_mul]

theorem weight_vanish {n j : ℕ} (b : ℕ) (hj : n < j) : weights b n j = 0 := by
  have hh := count_weight b n j
  rw [bin, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (center_pos b n).ne'

#print axioms word_arg
#print axioms binomial
#print axioms center_pos
#print axioms count_weight
#print axioms weight_vanish
theorem right_site (b n j : ℕ) :
    siteArg (2*n+b) (n+b+j) = offset b * (1 / 256) ^ j := by
  unfold siteArg offset
  rw [pow_add, pow_mul, pow_add _ (n+b), pow_add _ n]
  have h : ((16 : ℝ)^2)^n * (1 / 256)^n = 1 := by rw [← mul_pow]; norm_num
  have h' : (16 : ℝ)^b * (1 / 256)^b = (1 / 16)^b := by rw [← mul_pow]; norm_num
  trans ((16 : ℝ)^2)^n * (1 / 256)^n * (16^b * (1 / 256)^b) * (1 / 256)^j
  · ring
  · rw [h, h', one_mul]

theorem flip_site {N k : ℕ} (hk : k ≤ N) :
    siteArg N (N-k) = 1 / siteArg N k := by
  apply (eq_div_iff (by unfold siteArg; positivity : siteArg N k ≠ 0)).mpr
  unfold siteArg
  rw [mul_mul_mul_comm, ← mul_pow, ← pow_add, Nat.sub_add_cancel hk, ← mul_pow]
  norm_num

theorem split_sum (n : ℕ) {b : ℕ} (hb : b ≤ 1) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (2*n+b+1), f k) =
    half b * (f (n + b) + f n) +
      ∑ j ∈ Finset.range n, (f (n + b + (j + 1)) + f (n - (j + 1))) := by
  rw [show 2*n+b+1 = n + (b+1) + n by omega,
    Finset.sum_range_add, Finset.sum_range_add,
    ← Finset.sum_range_reflect f n, Finset.sum_add_distrib]
  simp_rw [show ∀ j : ℕ, n-1-j=n-(j+1) by intro j; omega,
    show ∀ j : ℕ, n+(b+1)+j=n+b+(j+1) by intro j; omega]
  have hh : (∑ j ∈ Finset.range (b+1), f (n+j)) = half b * (f (n + b) + f n) := by
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
      norm_num [Finset.sum_range_succ, half] <;> ring
  rw [hh]
  ring

theorem mirrored (g : ℝ → ℝ) {b n j : ℕ} (hj : j ≤ n) :
    let N := 2*n+b
    let x := offset b * (1 / 256) ^ j
    bin N (n+b+j) * g (siteArg N (n+b+j)) + bin N (n-j) * g (siteArg N (n-j)) =
      centerMass b n * weights b n j * (g x + g (1 / x)) := by
  dsimp only
  have hsub : 2*n+b-(n+b+j)=n-j := by omega
  have h1 : siteArg (2*n+b) (n-j) = 1 / siteArg (2*n+b) (n+b+j) := by
    rw [← hsub, flip_site (by omega)]
  have h2 : bin (2*n+b) (n-j) = bin (2*n+b) (n+b+j) := by
    rw [← hsub, bin, bin, Nat.choose_symm (by omega)]
  rw [h1, h2, count_weight, right_site, mul_add]

#print axioms right_site
#print axioms flip_site
#print axioms split_sum
#print axioms mirrored
/-- A finite sum over all qubit words as a normalized series of pairs. -/
theorem regroup {b : ℕ} (hb : b ≤ 1) (n : ℕ) {g H : ℝ → ℝ}
    (h : ∀ x : ℝ, 0 < x → g x + g (1 / x) = H x) :
    (∑ x : Fin (2*n+b) → Bool, (1 / 2 : ℝ)^(2*n+b) *
      g (scale (2*n+b) * (∏ i, eigen (x i)))) =
      centerMass b n * weighted (half b) (offset b) (weights b n) H := by
  rw [binomial, split_sum n hb, weighted, tsum_eq_sum (s := Finset.range n), mul_add (centerMass b n),
    Finset.mul_sum]
  · have hu : 0 < offset b := by unfold offset; positivity
    have hc := mirrored g (b := b) (n := n) (j := 0) (by omega)
    simp only [Nat.add_zero, Nat.sub_zero, pow_zero, mul_one, h _ hu] at hc
    rw [hc]
    apply congrArg₂ (· + ·)
    · ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hh := mirrored g (b := b) (n := n) (j := j+1) hj'
      dsimp only at hh
      rw [hh, h _ (by positivity)]
      have hs : offset b * (1 / 256) ^ (j+1) = site (offset b) j := by
        unfold site
        rw [pow_succ]
        ring
      rw [hs, mul_assoc]
  · intro j hj
    rw [weight_vanish b (by simp only [Finset.mem_range] at hj; omega), zero_mul]

theorem center_odd (n : ℕ) : centerMass 1 n = centerMass 0 (n+1) := by
  have hh : (2*(n+1)).choose (n+1) = 2 * (2*n+1).choose (n+1) := by
    rw [show 2*(n+1)=2*n+1+1 by omega, Nat.choose_succ_succ, Nat.choose_symm_half]
    omega
  unfold centerMass bin
  simp only [Nat.add_zero, hh, Nat.cast_mul, Nat.cast_ofNat]
  rw [show 2*(n+1)=2*n+1+1 by omega, pow_succ]
  ring

theorem center_step (n : ℕ) :
    centerMass 0 (n+1) = centerMass 0 n * ((2*(n : ℝ)+1)/(2*(n+1))) := by
  rw [← center_odd]
  have hh := congrArg (fun k : ℕ => (k : ℝ)) (Nat.add_one_mul_choose_eq (2*n) n)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hh
  unfold centerMass bin
  simp only [Nat.add_zero, pow_succ]
  field_simp
  linarith only [hh]

theorem center_decay (n : ℕ) : centerMass 0 n ^ 2 * (n + 1 : ℝ) ≤ 1 := by
  induction n with
  | zero => norm_num [centerMass, bin]
  | succ n ih =>
    rw [center_step, mul_pow, mul_assoc, Nat.cast_succ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) ih
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) n]

#print axioms regroup
#print axioms center_odd
#print axioms center_step
#print axioms center_decay
theorem center_zero {b : ℕ} (hb : b ≤ 1) :
    Tendsto (centerMass b) atTop (𝓝 0) := by
  have he : Tendsto (centerMass 0) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      exact .of_forall fun n => ha.trans (center_pos 0 n)
    · intro a ha
      have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds (sq_pos_of_pos ha))
      filter_upwards [hh] with n hn
      have h := (le_div_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr (center_decay n)
      exact lt_of_pow_lt_pow_left₀ 2 ha.le (lt_of_le_of_lt h hn)
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  · exact he
  · exact (he.comp (tendsto_add_atTop_nat 1)).congr' (.of_forall fun n => (center_odd n).symm)

theorem scale_pos (N : ℕ) : 0 < scale N := by unfold scale; positivity

theorem weighted_const_mul (d u r : ℝ) (w : ℕ → ℝ) (g : ℝ → ℝ) :
    weighted d u w (fun x => r * g x) = r * weighted d u w g := by
  unfold weighted
  simp_rw [show ∀ j, w (j+1) * (r * g (site u j)) =
      r * (w (j+1) * g (site u j)) by intro j; ring]
  rw [tsum_mul_left]
  ring

#print axioms center_zero
#print axioms scale_pos
#print axioms weighted_const_mul

open PureNullStein.Law
def qubit : Law Bool where
  w _ := 1 / 2
  eig := eigen
  nonneg _ := by norm_num
  mass := by norm_num [Fintype.sum_bool]
  positive x := by cases x <;> norm_num [eigen]
  varies := ⟨true, false, by norm_num [eigen]⟩

def plus (_ : Bool) : ℂ := (1 / (Real.sqrt 2 : ℝ) : ℝ)

theorem plus_realizes : qubit.Realizes plus := by
  intro i
  have hh : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), one_mul]
  simp only [plus, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hh]
  rfl

theorem trial_eq {r t x : ℝ} (hr : 0 < r) (ht : 0 < t) (hx : 0 < x) :
    trial r t * kernel x (trial r t) = 1 / (1 + r * (t * x)) := by
  have h := denom_pos hx (Ioo_subset_Icc_self (trial_mem hr ht))
  rw [kernel, ← div_eq_mul_inv]
  apply (div_eq_div_iff h.ne' (by positivity)).mpr
  unfold trial
  field_simp
  ring

theorem first_sum {ι : Type*} [Fintype ι] (Q : Law ι) {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) :
    1 / 2 - Q.first (trial r t) =
      ∑ i, Q.w i * (1 / 2 - 1 / (1 + r * (t * Q.eig i))) := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Q.mass, one_mul, first, moment,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← trial_eq hr ht (Q.positive i), pow_one]
  ring

theorem mass_sum {ι : Type*} [Fintype ι] (Q : Law ι) {r t : ℝ} (hr : 0 < r)
    (ht : 0 < t) :
    Q.first (trial r t) - Q.second (trial r t) =
      ∑ i, Q.w i * (r * J r (t * Q.eig i)) := by
  rw [first, second, moment, moment, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_one]
  have hid (a b w : ℝ) : a * (w * b) - a^2 * (w * b^2) = w * ((a*b) - (a*b)^2) := by
    ring
  rw [hid, trial_eq hr ht (Q.positive i)]
  have he := Q.positive i
  unfold J
  field_simp
  ring

#print axioms plus_realizes
#print axioms trial_eq
#print axioms first_sum
#print axioms mass_sum


def count (b n : ℕ) := 2*n+b-1
def med (b n : ℕ) := scale (2*n+b)

theorem qubit_paired {b : ℕ} (hb : b ≤ 1) :
    Paired qubit (count b) b (half b) (offset b) (med b) (centerMass b) := by
  intro r hr
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : count b n + 1 = 2*n+b := by unfold count; omega
  have ht := scale_pos (2*n+b)
  unfold med
  constructor
  · have hh := regroup (g := fun x => 1 / 2 - 1 / (1 + r * x)) (H := lossTerm r) hb n
      (by intro x hx; rw [loss_formula hr hx]; ring)
    rw [first_sum _ hr ht, div_eq_iff (center_pos b n).ne', mul_comm _ (centerMass b n)]
    simp only [copies, iid, qubit, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hc]
    exact hh
  · have hh := regroup (g := fun x => r * J r x) (H := fun x => r * valueTerm r x) hb n
      (by intro x hx; rw [← mul_add, pair_value hr hx])
    rw [weighted_const_mul] at hh
    rw [mass_sum _ hr ht, div_eq_iff (center_pos b n).ne', mul_comm _ (centerMass b n)]
    simp only [copies, iid, qubit, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hc]
    exact hh

theorem count_limit (b : ℕ) : Tendsto (count b) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_gt_atTop n] with j hj
  unfold count
  omega

def normalized (b n : ℕ) :=
  med b n * (qubit.copies (count b n)).minimum
      (tensorVector plus (count b n + 1)) (1 / 2) / centerMass b n

theorem qubit_prefactor {b : ℕ} (hb : b ≤ 1) {r : ℝ} (hr : 0 < r)
    (hz : root (half b) (offset b) r = 0) :
    Tendsto (normalized b) atTop (𝓝 (inverseFactor (half b) (offset b) r / 4)) := by
  have hh : Center (half b) (offset b) := by
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;> norm_num [Center, half, offset]
  exact parity_prefactor qubit plus_realizes hh hr hz (count_limit b)
    (fun n => scale_pos (2*n+b)) (center_pos b) (center_zero hb) (qubit_paired hb)

#print axioms qubit_paired
#print axioms count_limit
#print axioms qubit_prefactor


/-- For N = 2n+b, normalized b n is (257/16)^N times the actual
level-1/2 testing minimum divided by the central binomial probability.
For b = n = 0 the expression is irrelevant to either limit. -/
theorem qubit_separated :
    ∃ e o : ℝ, 0 < o ∧ o < 1 / 8 ∧ 1 / 8 < e ∧
      Tendsto (normalized 0) atTop (𝓝 e) ∧ Tendsto (normalized 1) atTop (𝓝 o) := by
  obtain ⟨r, ⟨hr, he⟩, _⟩ := parity_roots.1
  obtain ⟨s, ⟨hs, ho⟩, _⟩ := parity_roots.2
  have h16 : 0 < (1 / 16 : ℝ) := by norm_num
  have hepos : 0 < inverseFactor (1 / 2) 1 r := by
    have hu := (value_bounds hr zero_lt_one).1
    exact lt_of_lt_of_le (by positivity) (inverse_lower hr zero_lt_one)
  have hopos : 0 < inverseFactor 1 (1 / 16) s := by
    have hu := (value_bounds hs h16).1
    exact lt_of_lt_of_le (by positivity) (inverse_lower hs h16)
  obtain ⟨hl, hh'⟩ := parity_separation hr hs he ho
  have he' := (div_lt_iff₀ hepos).mp hl
  have ho' := (lt_div_iff₀ hopos).mp hh'
  refine ⟨inverseFactor (1 / 2) 1 r / 4, inverseFactor 1 (1 / 16) s / 4,
    by positivity, by linarith only [ho'], by linarith only [he'], ?_, ?_⟩
  · have hh0 : root (half 0) (offset 0) r = 0 := by simpa [half, offset] using he
    simpa [half, offset] using qubit_prefactor (by norm_num) hr hh0
  · have hh1 : root (half 1) (offset 1) s = 0 := by simpa [half, offset] using ho
    simpa [half, offset] using qubit_prefactor (by norm_num) hs hh1

theorem center_lower (n : ℕ) : 1 / 4 ≤ ((n : ℝ) + 1) * centerMass 0 (n+1)^2 := by
  induction n with
  | zero => norm_num [centerMass, bin, Nat.choose]
  | succ n ih =>
    rw [center_step (n+1), mul_pow, Nat.cast_succ, mul_comm (centerMass 0 (n+1) ^ 2),
      ← mul_assoc]
    refine ih.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) n]

#print axioms qubit_separated
#print axioms center_lower


/-- The actual matrix minimum at N = m + 1 copies, multiplied by
sqrt N times (257/16)^N. -/
def scaledOptimum (m : ℕ) :=
  Real.sqrt (m + 1) * (scale (m+1) * (qubit.copies m).minimum
    (tensorVector plus (m+1)) (1 / 2))

theorem square_at {n b : ℕ} (h : 0 < 2*n+b) :
    scaledOptimum (count b n) ^ 2 =
      ((2*n+b : ℕ) : ℝ) * centerMass b n ^ 2 * normalized b n ^ 2 := by
  have hc : count b n + 1 = 2*n+b := by unfold count; omega
  have hc' : (count b n : ℝ) + 1 = ((2*n+b : ℕ) : ℝ) := by exact_mod_cast hc
  have hs : scale (count b n + 1) = med b n := by rw [hc, med]
  unfold scaledOptimum normalized
  rw [mul_pow, Real.sq_sqrt (by positivity), hc', hs]
  have hp := center_pos b n
  field_simp

theorem adjacent_lower (n : ℕ)
    (h : normalized 1 n ^ 2 ≤ normalized 0 (n+1) ^ 2) :
    (normalized 0 (n+1) ^ 2 - normalized 1 n ^ 2) / 4 ≤
      scaledOptimum (count 0 (n+1)) ^ 2 - scaledOptimum (count 1 n) ^ 2 := by
  rw [square_at (by omega), square_at (by omega), center_odd]
  have ha := mul_le_mul_of_nonneg_right (center_lower n) (sub_nonneg.mpr h)
  have hb := mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (mul_nonneg (sq_nonneg (centerMass 0 (n+1))) (sub_nonneg.mpr h))
  have hc := mul_nonneg (sq_nonneg (centerMass 0 (n+1))) (sq_nonneg (normalized 0 (n+1)))
  push_cast
  linarith only [ha, hb, hc]

/-- At the explicit qubit pair there is no real limit for the normalized
testing probability. The proof compares adjacent sample sizes, so it
does not require a separate Stirling asymptotic. -/
theorem qubit_no_limit (a : ℝ) : ¬Tendsto scaledOptimum atTop (𝓝 a) := by
  intro hl
  obtain ⟨e, o, ho, ho', he, hev, hod⟩ := qubit_separated
  have hg := pow_lt_pow_left₀ (ho'.trans he) ho.le (show 2 ≠ (0 : ℕ) by decide)
  have h1 := (hev.comp (tendsto_add_atTop_nat 1)).pow 2
  have h2 := hod.pow 2
  have h3 := (hl.comp ((count_limit 0).comp (tendsto_add_atTop_nat 1))).pow 2
  have h4 := (hl.comp (count_limit 1)).pow 2
  have h5 : (e^2 - o^2) / 4 ≤ a^2 - a^2 := by
    refine le_of_tendsto_of_tendsto ((h1.sub h2).div_const 4) (h3.sub h4) ?_
    filter_upwards [h2.eventually_lt h1 hg] with n hn
    exact adjacent_lower n (le_of_lt hn)
  linarith only [h5, hg]

#print axioms square_at
#print axioms adjacent_lower
#print axioms qubit_no_limit
end
end PureNullStein.Parity


namespace PureNullStein.Parity
open Filter Law
open scoped Topology
noncomputable section

def beta (m : ℕ) := (qubit.copies m).minimum (tensorVector plus (m+1)) (1 / 2)

theorem optimum_pos {ι : Type*} [Fintype ι] (Q : Law ι) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    0 < Q.optimum q := by
  have ht := multiplier_pos hq
  have htq : trial 1 (multiplier q) = q := by
    have hm := hq.1
    unfold trial multiplier
    field_simp
    ring
  have hk : 0 < Q.first q - Q.second q := by
    rw [← htq, mass_sum _ zero_lt_one ht]
    obtain ⟨i, _, hi, _, _⟩ := Q.varies
    have hpos (j : ι) : 0 < 1 * J 1 (multiplier q * Q.eig j) := by
      have hh := Q.positive j
      unfold J
      positivity
    exact Finset.sum_pos' (fun j _ => mul_nonneg (Q.nonneg j) (hpos j).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (hpos i)⟩
  exact div_pos hk (mul_pos ht (Q.second_pos hq))

theorem beta_eventually_pos : ∀ᶠ n in atTop, 0 < beta n := by
  have hu := qubit.eventual_unique (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hu] with n hn
  obtain ⟨hpos, q, ⟨hq, hval⟩, _⟩ := hn
  have hv := qubit.tensor_realizes plus_realizes (n+1) hpos
  unfold beta copies
  rw [← hval, minimum_eq _ hv hq]
  exact optimum_pos _ hq

/-- At the median, the Gaussian shift vanishes. For this qubit law
D = log₂(257/16). This expression is in bits. -/
def residual (m : ℕ) :=
  -Real.log (beta m) / Real.log 2 - (m + 1) * (Real.log (257 / 16) / Real.log 2) -
    1 / 2 * (Real.log (m + 1) / Real.log 2)

theorem residual_exponential (m : ℕ) (hb : 0 < beta m) :
    Real.exp (residual m * (-Real.log 2)) = scaledOptimum m := by
  have hn : (0 : ℝ) < m + 1 := by positivity
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : 0 < scale (m+1) := scale_pos _
  have hx : 0 < scaledOptimum m := mul_pos (Real.sqrt_pos.mpr hn) (mul_pos he hb)
  rw [← Real.exp_log hx]
  congr 1
  change residual m * (-Real.log 2) = Real.log (Real.sqrt (m+1) * (scale (m+1) * beta m))
  rw [Real.log_mul (Real.sqrt_pos.mpr hn).ne' (mul_pos he hb).ne',
    Real.log_sqrt hn.le, Real.log_mul he.ne' hb.ne', scale, Real.log_pow, Nat.cast_succ]
  unfold residual
  field_simp
  ring

theorem residual_no_limit (a : ℝ) : ¬Tendsto residual atTop (𝓝 a) := by
  intro hl
  have hc := (Real.continuous_exp.tendsto _).comp (hl.mul_const (-Real.log 2))
  refine qubit_no_limit _ (hc.congr' ?_)
  filter_upwards [beta_eventually_pos] with n hn
  exact residual_exponential n hn

#print axioms optimum_pos
#print axioms beta_eventually_pos
#print axioms residual_exponential
#print axioms residual_no_limit
end
end PureNullStein.Parity
