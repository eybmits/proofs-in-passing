module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! A rank-independent positive Choi cone on the three-copy moment of a code projector. -/
@[expose] public section
namespace PILoss
open Matrix
open scoped ComplexOrder Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The basis permutation exchanging the first and third factors. -/
def swap13 : Matrix (ι × κ × ι) (ι × κ × ι) ℂ :=
  fun i j ↦ if j = (i.2.2, i.2.1, i.1) then 1 else 0

/-- The Kronecker product in physical factor order `1,2,3`. -/
def tensor3 (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (C : Matrix ι ι ℂ) :
    Matrix (ι × κ × ι) (ι × κ × ι) ℂ :=
  fun i j ↦ A i.1 j.1 * B i.2.1 j.2.1 * C i.2.2 j.2.2

/-- Partial transposition in the fixed basis of the third factor. -/
def pt3 (M : Matrix (ι × κ × ι) (ι × κ × ι) ℂ) : Matrix (ι × κ × ι) (ι × κ × ι) ℂ :=
  fun i j ↦ M (i.1, i.2.1, j.2.2) (j.1, j.2.1, i.2.2)

/-- The map inserting `vec A` in physical slots one and three. -/
def insertVec (A : Matrix ι ι ℂ) : Matrix (ι × κ × ι) κ ℂ :=
  fun i k ↦ if k = i.2.1 then A i.1 i.2.2 else 0

lemma swap13_mul_apply (M : Matrix (ι × κ × ι) (ι × κ × ι) ℂ) (i j : ι × κ × ι) :
    ((swap13 (ι := ι) (κ := κ)) * M) i j = M (i.2.2, i.2.1, i.1) j := by
  classical
  simp [Matrix.mul_apply, swap13, ite_mul]

/-- Exact factorization for complex matrices, with an arbitrary middle factor. -/
theorem pt3_swap_tensor3 (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    pt3 (swap13 * tensor3 Aᴴ B A) = (insertVec A) * B * (insertVec A)ᴴ := by
  classical
  ext i j
  simp only [pt3, swap13_mul_apply]
  simp [tensor3, Matrix.mul_apply, insertVec, Matrix.conjTranspose_apply, apply_ite,
    mul_comm]
  ring

/-- Positive spectator matrices give a positive partial transpose of the swap product. -/
theorem pt3_swap_tensor3_pos (A : Matrix ι ι ℂ) {B : Matrix κ κ ℂ} (hB : B.PosSemidef) :
    (pt3 (swap13 * tensor3 Aᴴ B A)).PosSemidef := by
  rw [pt3_swap_tensor3]
  exact hB.mul_mul_conjTranspose_same _

/-- The physical cone for every Hermitian idempotent and arbitrary subsequent congruence.
The latter includes spin time reversal on the third physical factor. -/
theorem projector_choi (P : Matrix ι ι ℂ) (hH : P.IsHermitian) (hI : P * P = P)
    (U : Matrix (ι × ι × ι) (ι × ι × ι) ℂ) :
    (U * pt3 (swap13 * tensor3 P P P) * Uᴴ).PosSemidef := by
  have hP : P.PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose P
    rwa [hH.eq, hI] at h
  have h := pt3_swap_tensor3_pos P hP
  rw [hH.eq] at h
  exact h.mul_mul_conjTranspose_same U

/-- The matrix |u⟩⟨v| in the physical magnetic basis. -/
def dyad (u v : ι → ℂ) : Matrix ι ι ℂ := fun i j ↦ u i * star (v j)

/-- The unnormalized rank-at-most-two encoding matrix. -/
def pairSum (u v : ι → ℂ) := dyad u u + dyad v v

/-- The lifted Gram matrix for `vec A` in copies one and three. -/
def gram (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) := insertVec A * B * (insertVec A)ᴴ

omit [Fintype ι] [DecidableEq ι] in
lemma gram_apply (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (i j : ι × κ × ι) :
    gram A B i j = A i.1 i.2.2 * B i.2.1 j.2.1 * star (A j.1 j.2.2) := by
  classical
  simp [gram, Matrix.mul_apply, insertVec, Matrix.conjTranspose_apply, apply_ite]

/-- Five explicit Gram terms give the second cone, including the two repeated
  off-diagonal terms. The column vectors need not be real or orthonormal. -/
theorem complement_factorization (u v : ι → ℂ) (B : Matrix κ κ ℂ) :
    pt3 (tensor3 (pairSum u v) B (pairSum u v)) +
        pt3 (tensor3 (pairSum u v) B (pairSum u v)) -
        pt3 (swap13 * tensor3 (pairSum u v) B (pairSum u v)) =
      gram (dyad u u - dyad v v) B + gram (dyad u v) B + gram (dyad u v) B +
        gram (dyad v u) B + gram (dyad v u) B := by
  classical
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, gram_apply, pt3, swap13_mul_apply,
    tensor3, pairSum, dyad, star_sub, star_mul, star_star]
  ring

/-- Rank-at-most-two complement positivity for an arbitrary positive spectator. -/
theorem complement_pos (u v : ι → ℂ) {B : Matrix κ κ ℂ} (hB : B.PosSemidef) :
    (pt3 (tensor3 (pairSum u v) B (pairSum u v)) +
        pt3 (tensor3 (pairSum u v) B (pairSum u v)) -
        pt3 (swap13 * tensor3 (pairSum u v) B (pairSum u v))).PosSemidef := by
  rw [complement_factorization]
  have hg (A : Matrix ι ι ℂ) : (gram A B).PosSemidef :=
    hB.mul_mul_conjTranspose_same _
  exact ((((hg _).add (hg _)).add (hg _)).add (hg _)).add (hg _)

omit [DecidableEq ι] in
/-- The traceless part of the code operator space has zero Hilbert–Schmidt
  pairing with every detected observable, for arbitrary compression scalars. -/
theorem kl_traceless (P T A : Matrix ι ι ℂ) (c : ℂ)
    (hc : P * Tᴴ * P = c • P) (hl : P * A = A) (hr : A * P = A)
    (ht : A.trace = 0) : (Tᴴ * A).trace = 0 := by
  have h : ((P * Tᴴ * P) * A).trace = (Tᴴ * A).trace := calc
    _ = (P * (Tᴴ * (P * A))).trace := by simp only [Matrix.mul_assoc]
    _ = (P * (Tᴴ * A)).trace := by rw [hl]
    _ = ((Tᴴ * A) * P).trace := Matrix.trace_mul_comm _ _
    _ = (Tᴴ * (A * P)).trace := by rw [Matrix.mul_assoc]
    _ = (Tᴴ * A).trace := by rw [hr]
  rw [← h, hc, Matrix.smul_mul, hl, Matrix.trace_smul, ht, smul_zero]

/-- The Hilbert–Schmidt pairing in the fixed physical basis. -/
def hs (T A : Matrix ι ι ℂ) : ℂ := ∑ i, ∑ j, star (T i j) * A i j

omit [DecidableEq ι] in
theorem hs_eq_trace (T A : Matrix ι ι ℂ) : hs T A = (Tᴴ * A).trace := by
  simp only [hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

omit [DecidableEq ι] in
/-- Contracting an inserted vector against another one acts by their physical
  Hilbert–Schmidt pairing on the middle factor. -/
theorem insertVec_inner (T A : Matrix ι ι ℂ) :
    (insertVec (κ := κ) T)ᴴ * insertVec A = hs T A • (1 : Matrix κ κ ℂ) := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp [hs, Matrix.mul_apply, insertVec, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, apply_ite, ite_mul]
  · simp [hs, Matrix.mul_apply, insertVec, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, apply_ite, ite_mul, h]

omit [DecidableEq ι] in
lemma gram_row_zero (T A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (h : hs T A = 0) :
    (insertVec (κ := κ) T)ᴴ * gram A B = 0 := by
  simp only [gram, ← Matrix.mul_assoc, insertVec_inner, h, zero_smul, Matrix.zero_mul]

/-- The three scalar conditions are the two off-diagonal entries and the
  difference of diagonal entries of the compression in the two codewords. -/
def DetectsInPair (T : Matrix ι ι ℂ) (u v : ι → ℂ) : Prop :=
  hs T (dyad u u) = hs T (dyad v v) ∧ hs T (dyad u v) = 0 ∧ hs T (dyad v u) = 0

/-- Each detected operator kills a complete first–third row of the traceless
  partial-transpose cone. This assertion includes its off-diagonal blocks. -/
theorem complement_detected_row (T : Matrix ι ι ℂ) (u v : ι → ℂ) (B : Matrix κ κ ℂ)
    (h : DetectsInPair T u v) :
    (insertVec (κ := κ) T)ᴴ * (pt3 (tensor3 (pairSum u v) B (pairSum u v)) +
        pt3 (tensor3 (pairSum u v) B (pairSum u v)) -
        pt3 (swap13 * tensor3 (pairSum u v) B (pairSum u v))) = 0 := by
  have hz : hs T (dyad u u - dyad v v) = 0 := by
    rw [hs_eq_trace, Matrix.mul_sub, Matrix.trace_sub, ← hs_eq_trace, ← hs_eq_trace, h.1, sub_self]
  rw [complement_factorization]
  simp only [Matrix.mul_add, gram_row_zero _ _ _ hz, gram_row_zero _ _ _ h.2.1,
    gram_row_zero _ _ _ h.2.2, zero_add]

omit [DecidableEq ι] in
/-- The measured logical matrix entry is the conjugate of the corresponding
  Hilbert–Schmidt pairing with a code matrix unit. -/
theorem hs_dyad_columns {δ : Type*} (T : Matrix ι ι ℂ) (V : Matrix ι δ ℂ) (a b : δ) :
    hs T (dyad (fun i ↦ V i a) (fun i ↦ V i b)) = star ((Vᴴ * T * V) a b) := by
  simp only [hs, dyad, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul,
    Finset.sum_mul, RCLike.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp
  ring

omit [DecidableEq ι] in
/-- The usual scalar Knill–Laflamme compression implies the precise three
  equalities used by the low-spin row annihilation theorem. -/
theorem compression_detects (T : Matrix ι ι ℂ) (V : Matrix ι (Fin 2) ℂ) (c : ℂ)
    (hc : Vᴴ * T * V = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    DetectsInPair T (fun i ↦ V i 0) (fun i ↦ V i 1) := by
  simp [DetectsInPair, hs_dyad_columns, hc]

omit [Fintype ι] [DecidableEq ι] in
/-- A two-column encoding gives the sum of its two column projectors. -/
theorem pairSum_columns (V : Matrix ι (Fin 2) ℂ) :
    pairSum (fun i ↦ V i 0) (fun i ↦ V i 1) = V * Vᴴ := by
  ext i j
  simp [pairSum, dyad, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- The two-column, scalar-compression form of the complete row-annihilation
  identity, directly in terms of the physical matrix `P = VVᴴ`. -/
theorem complement_kl_row (T : Matrix ι ι ℂ) (V : Matrix ι (Fin 2) ℂ) (c : ℂ)
    (hc : Vᴴ * T * V = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (B : Matrix κ κ ℂ) :
    (insertVec (κ := κ) T)ᴴ * (pt3 (tensor3 (V * Vᴴ) B (V * Vᴴ)) +
        pt3 (tensor3 (V * Vᴴ) B (V * Vᴴ)) -
        pt3 (swap13 * tensor3 (V * Vᴴ) B (V * Vᴴ))) = 0 := by
  rw [← pairSum_columns V]
  exact complement_detected_row T _ _ B (compression_detects T V c hc)

section Average
open MeasureTheory
variable {α : Type*} [MeasurableSpace α]

/-- The expectation of a matrix, specified entrywise. -/
noncomputable def average (μ : Measure α) (f : α → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j ↦ ∫ a, f a i j ∂μ

omit [DecidableEq ι] in
/-- An entrywise integrable field of positive matrices has positive average. -/
theorem average_pos (μ : Measure α) (f : α → Matrix ι ι ℂ)
    (hi : ∀ i j, Integrable (fun a ↦ f a i j) μ) (hp : ∀ a, (f a).PosSemidef) :
    (average μ f).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change (starRingEnd ℂ) (∫ a, f a j i ∂μ) = ∫ a, f a i j ∂μ
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ (hp a).isHermitian.apply i j)
  · intro x
    have hint (i j : ι) : Integrable (fun a ↦ star (x i) * (f a i j * x j)) μ :=
      ((hi i j).mul_const (x j)).const_mul (star (x i))
    have ht : (∫ a, ∑ i, ∑ j, star (x i) * (f a i j * x j) ∂μ) =
        ∑ i, ∑ j, star (x i) * ((∫ a, f a i j ∂μ) * x j) := by
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hint i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ ↦ hint i j)]
      simp only [integral_const_mul, integral_mul_const]
    simp only [dotProduct, mulVec, Pi.star_apply, average, Finset.mul_sum]
    rw [← ht]
    apply integral_nonneg
    intro a
    change (0 : ℂ) ≤ ∑ i, ∑ j, star (x i) * (f a i j * x j)
    simpa only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum] using
      (hp a).dotProduct_mulVec_nonneg x

/-- The swap–Choi inequality for the average three-copy moment. Normalized Haar
  measure on collective rotations is one admissible distribution. -/
theorem averaged_projector_choi (μ : Measure α) (P : α → Matrix ι ι ℂ)
    (hH : ∀ a, (P a).IsHermitian) (hI : ∀ a, P a * P a = P a)
    (hi : ∀ i j, Integrable (fun a ↦ tensor3 (P a) (P a) (P a) i j) μ)
    (U : Matrix (ι × ι × ι) (ι × ι × ι) ℂ) :
    (U * pt3 (swap13 * average μ (fun a ↦ tensor3 (P a) (P a) (P a))) * Uᴴ).PosSemidef := by
  have h : pt3 (swap13 * average μ (fun a ↦ tensor3 (P a) (P a) (P a))) =
      average μ (fun a ↦ pt3 (swap13 * tensor3 (P a) (P a) (P a))) := by
    ext i j
    simp only [pt3, swap13_mul_apply, average]
  rw [h]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same _ U
  apply average_pos
  · intro i j
    simp only [pt3, swap13_mul_apply]
    exact hi _ _
  · intro a
    have hpos := projector_choi (P a) (hH a) (hI a) 1
    simpa only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using hpos

end Average

#print axioms pt3_swap_tensor3
#print axioms pt3_swap_tensor3_pos
#print axioms projector_choi
#print axioms complement_factorization
#print axioms complement_pos
#print axioms kl_traceless
#print axioms averaged_projector_choi
#print axioms complement_kl_row
end PILoss
