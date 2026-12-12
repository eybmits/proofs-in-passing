module

public import Choi
import Mathlib.Tactic.Ring

/-! Lifted Knill–Laflamme detection in physical tensor order. -/
@[expose] public section
namespace PILoss
open Matrix
open scoped Matrix ComplexOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Two-factor tensor product in physical order. -/
def tensor2 (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  fun i j ↦ A i.1 j.1 * B i.2 j.2

/-- Trace out the third physical factor by summing matching row/column coordinates. -/
def partialTrace3 (M : Matrix (ι × κ × ι) (ι × κ × ι) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  fun i j ↦ ∑ t, M (i.1, i.2, t) (j.1, j.2, t)

/-- The measured partial trace, defined using literal multiplication by `I⊗I⊗E`. -/
def contract3 (E : Matrix ι ι ℂ) (M : Matrix (ι × κ × ι) (ι × κ × ι) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ := partialTrace3 (tensor3 1 1 E * M)

lemma contract3_apply (E : Matrix ι ι ℂ) (M : Matrix (ι × κ × ι) (ι × κ × ι) ℂ)
    (i j : ι × κ) : contract3 E M i j =
      ∑ t, ∑ s, E t s * M (i.1, i.2, s) (j.1, j.2, t) := by
  classical
  simp [contract3, partialTrace3, Matrix.mul_apply, tensor3, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, apply_ite]

/-- The first/third swap returns the outside factors in the order `C E A`. -/
theorem contract3_swap_tensor3 (E A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (C : Matrix ι ι ℂ) :
    contract3 E (swap13 * tensor3 A B C) = tensor2 (C * E * A) B := by
  classical
  ext i j
  simp only [contract3_apply, swap13_mul_apply]
  simp only [tensor3, tensor2, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Without the swap the same contraction produces the scalar trace `Tr(EC)`. -/
theorem contract3_tensor3 (E A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (C : Matrix ι ι ℂ) :
    contract3 E (tensor3 A B C) = (E * C).trace • tensor2 A B := by
  classical
  ext i j
  simp only [contract3_apply, tensor3, tensor2, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The swapped term minus one half of the unpermuted three-copy moment. -/
noncomputable def swapDifference (M : Matrix (ι × κ × ι) (ι × κ × ι) ℂ) :=
  swap13 * M - (1 / 2 : ℂ) • M

lemma contract3_swapDifference (E : Matrix ι ι ℂ)
    (M : Matrix (ι × κ × ι) (ι × κ × ι) ℂ) :
    contract3 E (swapDifference M) = contract3 E (swap13 * M) - (1/2 : ℂ) • contract3 E M := by
  ext i j
  simp only [contract3_apply, swapDifference, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The physically contracted lifted detection equation, valid with arbitrary
  complex degeneracy scalar. The spectator factor is unrestricted. -/
theorem lifted_detection_zero (E P : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (hc : P * E * P = ((P * E).trace / 2) • P) :
    contract3 E (swapDifference (tensor3 P B P)) = 0 := by
  rw [contract3_swapDifference, contract3_swap_tensor3, contract3_tensor3, hc,
    Matrix.trace_mul_comm E P]
  ext i j
  simp [tensor2, Matrix.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- The trace of a rank-two idempotent fixes any scalar compression. -/
theorem normalized_compression (E P : Matrix ι ι ℂ) (c : ℂ)
    (hI : P * P = P) (hTr : P.trace = 2) (hc : P * E * P = c • P) :
    P * E * P = ((P * E).trace / 2) • P := by
  have h := congrArg Matrix.trace hc
  rw [Matrix.trace_mul_cycle P E P, hI, Matrix.trace_smul, hTr, smul_eq_mul] at h
  rw [hc, h]
  congr 1
  ring

/-- Rank-two lifted detection with an arbitrary scalar compression coefficient. -/
theorem lifted_detection_of_scalar (E P : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (c : ℂ)
    (hI : P * P = P) (hTr : P.trace = 2) (hc : P * E * P = c • P) :
    contract3 E (swapDifference (tensor3 P B P)) = 0 :=
  lifted_detection_zero E P B (normalized_compression E P c hI hTr hc)

section Average
open MeasureTheory
variable {α : Type*} [MeasurableSpace α]

lemma contract3_average (μ : Measure α) (E : Matrix ι ι ℂ)
    (f : α → Matrix (ι × κ × ι) (ι × κ × ι) ℂ)
    (hi : ∀ i j, Integrable (fun a ↦ f a i j) μ) :
    contract3 E (average μ f) = average μ (fun a ↦ contract3 E (f a)) := by
  ext i j
  simp only [average, contract3_apply]
  symm
  have hint (t s : ι) : Integrable
      (fun a ↦ E t s * f a (i.1, i.2, s) (j.1, j.2, t)) μ := (hi _ _).const_mul _
  rw [integral_finsetSum _ (fun t _ ↦ integrable_finsetSum _ (fun s _ ↦ hint t s))]
  apply Finset.sum_congr rfl
  intro t _
  rw [integral_finsetSum _ (fun s _ ↦ hint t s)]
  simp only [integral_const_mul]

lemma swapDifference_apply (M : Matrix (ι × κ × ι) (ι × κ × ι) ℂ) (i j : ι × κ × ι) :
    swapDifference M i j = M (i.2.2, i.2.1, i.1) j - (1/2 : ℂ) * M i j := by
  simp [swapDifference, swap13_mul_apply, smul_eq_mul]

lemma swapDifference_average (μ : Measure α) (f : α → Matrix (ι × κ × ι) (ι × κ × ι) ℂ)
    (hi : ∀ i j, Integrable (fun a ↦ f a i j) μ) :
    swapDifference (average μ f) = average μ (fun a ↦ swapDifference (f a)) := by
  ext i j
  simp only [average, swapDifference_apply]
  rw [integral_sub (hi _ _) ((hi _ _).const_mul _), integral_const_mul]

/-- The basis-independent lifted detection equation for an averaged moment. -/
theorem averaged_lifted_detection (μ : Measure α) (E : Matrix ι ι ℂ)
    (P : α → Matrix ι ι ℂ) (B : α → Matrix κ κ ℂ)
    (hi : ∀ i j, Integrable (fun a ↦ tensor3 (P a) (B a) (P a) i j) μ)
    (hc : ∀ a, P a * E * P a = (((P a) * E).trace / 2) • P a) :
    contract3 E (swapDifference (average μ (fun a ↦ tensor3 (P a) (B a) (P a)))) = 0 := by
  rw [swapDifference_average _ _ hi, contract3_average]
  · have h (a : α) := lifted_detection_zero E (P a) (B a) (hc a)
    ext i j
    simp only [average, h, Matrix.zero_apply, integral_zero]
  · intro i j
    simp only [swapDifference_apply]
    exact (hi _ _).sub ((hi _ _).const_mul _)

/-- Physical conjugation by the matrix of a collective rotation. -/
def rotated (U P : Matrix ι ι ℂ) : Matrix ι ι ℂ := U * P * Uᴴ

/-- Lifted detection on an averaged collective orbit. The hypothesis on the
  unrotated code asks it to detect each pulled-back observable `Uᴴ E U`. -/
theorem averaged_rotated_lifted_detection (μ : Measure α) (P E : Matrix ι ι ℂ)
    (U : α → Matrix ι ι ℂ) (hU : ∀ a, (U a)ᴴ * U a = 1)
    (hI : P * P = P) (hTr : P.trace = 2)
    (hc : ∀ a, ∃ c : ℂ, P * ((U a)ᴴ * E * U a) * P = c • P)
    (hi : ∀ i j, Integrable (fun a ↦
      tensor3 (rotated (U a) P) (rotated (U a) P) (rotated (U a) P) i j) μ) :
    contract3 E (swapDifference (average μ (fun a ↦
      tensor3 (rotated (U a) P) (rotated (U a) P) (rotated (U a) P)))) = 0 := by
  apply averaged_lifted_detection _ _ _ _ hi
  intro a
  obtain ⟨c, h⟩ := hc a
  apply normalized_compression E _ c
  · calc
      _ = U a * (P * ((U a)ᴴ * U a) * P) * (U a)ᴴ := by simp only [rotated, Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, hI]; rfl
  · rw [rotated, Matrix.trace_mul_cycle, hU, Matrix.one_mul, hTr]
  · calc
      _ = U a * (P * ((U a)ᴴ * E * U a) * P) * (U a)ᴴ := by
        simp only [rotated, Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_smul, Matrix.smul_mul]; rfl

end Average

#print axioms contract3_swap_tensor3
#print axioms contract3_tensor3
#print axioms lifted_detection_zero
#print axioms lifted_detection_of_scalar
#print axioms averaged_lifted_detection
#print axioms averaged_rotated_lifted_detection
end PILoss
