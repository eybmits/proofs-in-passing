module
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

@[expose] public section
namespace PILoss
open Matrix
open scoped Matrix ComplexOrder MatrixOrder
variable {ι : Type*}

/-- A real part can be taken after twirling, without any real-amplitude
hypothesis on the code. -/
theorem realification_pos (M : Matrix ι ι ℂ) (hM : M.PosSemidef) :
    (Matrix.of fun i j ↦ ((M i j).re : ℂ)).PosSemidef := by
  have h := (hM.add hM.transpose).smul (show 0 ≤ (1/2:ℝ) by norm_num)
  convert h using 1
  ext i j
  have hij := congrFun (congrFun hM.isHermitian.eq i) j
  change star (M j i) = M i j at hij
  change ((M i j).re : ℂ) = (1/2:ℝ) • (M i j + M j i)
  rw [← hij]
  apply Complex.ext <;> simp [Complex.real_smul]
  all_goals ring

/-- The nonnegative trace pairing underlying the rational dual test.
The input matrices may have complex entries and need not commute. -/
theorem trace_pair_nonneg [Fintype ι] {S H : Matrix ι ι ℂ} (hS : S.PosSemidef) (hH : H.PosSemidef) :
    0 ≤ ((S * H).trace).re := by
  classical
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  rw [hB, Matrix.star_eq_conjTranspose, ← Matrix.trace_mul_cycle B H Bᴴ]
  exact (Complex.nonneg_iff.mp (hH.mul_mul_conjTranspose_same B).trace_nonneg).1

/-- A certificate with right-hand side −1/2 rules out any feasible PSD
blocks. Each index can carry a different block dimension. -/
theorem endpoint_dual_contradiction {α : Type*} [Fintype α] {N : α → ℕ}
    (S H : (i : α) → Matrix (Fin (N i)) (Fin (N i)) ℂ)
    (hS : ∀ i, (S i).PosSemidef) (hH : ∀ i, (H i).PosSemidef)
    (eq : (∑ i, ((S i * H i).trace).re) = -(1/2:ℝ)) : False := by
  have hn : 0 ≤ ∑ i, ((S i * H i).trace).re :=
    Finset.sum_nonneg fun i _ ↦ trace_pair_nonneg (hS i) (hH i)
  rw [eq] at hn
  norm_num at hn

end PILoss
