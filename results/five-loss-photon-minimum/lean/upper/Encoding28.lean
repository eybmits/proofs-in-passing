import OrderedLoss
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace FiveLoss.Upper28
open ComplexConjugate

private theorem no_loss (f : ℕ → ℂ) : loss 0 0 f = f := by
  funext j; simp [loss,derivCoef]

/-- The two columns are orthonormal in the 28-quantum Fock inner product. -/
theorem fock_orthonormal (b c : Bool) :
    fockInner 28 (code b) (code c) = if b=c then 1 else 0 := by
  simpa only [lossGram,ite_true,Nat.sub_zero,no_loss] using code_orthonormal b c

private theorem support (b : Bool) {j : ℕ} (hj : 28 < j) : code b j = 0 := by
  have hu : u j = zero := by unfold u; split <;> first | omega | rfl
  have hv : v j = zero := by unfold v; split <;> first | omega | rfl
  cases b <;> simp [code,raw0,raw1,hu,hv,ev,zero]

noncomputable def encoder : (Bool → ℂ) →ₗ[ℂ] (Fin 29 → ℂ) where
  toFun := fun a j => a false * code false j + a true * code true j
  map_add' x y := by funext j; simp; ring
  map_smul' c x := by funext j; simp; ring

/-- Projection of a Fock vector onto a codeword. -/
noncomputable def decodeComponent (b : Bool) (x : Fin 29 → ℂ) : ℂ :=
  fockInner 28 (code b) (fun j => if hj : j<29 then x ⟨j,hj⟩ else 0)

private theorem inner_linear (b : Bool) (c d : ℂ) :
    fockInner 28 (code b) (fun j => c * code false j + d * code true j) =
      c*fockInner 28 (code b) (code false) + d*fockInner 28 (code b) (code true) := by
  unfold fockInner
  rw [← List.sum_map_mul_left,← List.sum_map_mul_left,← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro j hj
  ring

/-- Explicit left inverse for the two-column encoder into the 29-dimensional
complex fixed-number sector. In particular its image has dimension two. -/
theorem decoder_encoder (a : Bool → ℂ) (b : Bool) : decodeComponent b (encoder a) = a b := by
  unfold decodeComponent
  have hex : (fun j => if hj : j<29 then encoder a ⟨j,hj⟩ else 0) =
      (fun j => a false * code false j + a true * code true j) := by
    funext j; split
    · rfl
    · have h : 28 < j := by omega
      simp only [support _ h,mul_zero,add_zero]
  rw [hex,inner_linear,fock_orthonormal,fock_orthonormal]
  cases b <;> simp

theorem encoder_injective : Function.Injective encoder := by
  intro a d h; funext b
  simpa only [decoder_encoder] using congrArg (decodeComponent b) h

/-- The image in the 29-dimensional fixed-number coordinate space has rank two. -/
theorem encoder_rank : Module.finrank ℂ (LinearMap.range encoder) = 2 := by
  rw [LinearMap.finrank_range_of_inj encoder_injective,Module.finrank_fintype_fun_eq_card]
  decide

noncomputable def extend29 (x : Fin 29 → ℂ) (j : ℕ) : ℂ :=
  if h : j<29 then x ⟨j,h⟩ else 0

noncomputable def logicalBasis (b : Bool) : Bool → ℂ := fun c => if b=c then 1 else 0

theorem encoder_basis (b : Bool) : extend29 (encoder (logicalBasis b)) = code b := by
  funext j
  by_cases h : j<29
  · cases b <;> simp [extend29,h,encoder, logicalBasis]
  · simp [extend29,h,support _ (by omega : 28 < j)]

/-- An explicit rank-two subspace of the 28-quantum sector, with orthonormal
basis and scalar compressions for all pairs of ordered words of length ≤ 5. -/
theorem rankTwo_correctsFive :
    Module.finrank ℂ (LinearMap.range encoder) = 2 ∧
    (∀ b c : Bool, fockInner 28 (extend29 (encoder (logicalBasis b)))
      (extend29 (encoder (logicalBasis c))) = if b=c then 1 else 0) ∧
    ∀ w v : List Bool, w.length ≤ 5 → v.length ≤ 5 →
      ∃ a : ℂ, ∀ b c : Bool, wordGram w v (extend29 (encoder (logicalBasis b)))
        (extend29 (encoder (logicalBasis c))) = if b=c then a else 0 := by
  simp only [encoder_basis]
  exact ⟨encoder_rank,fock_orthonormal,orderedLossKL⟩

#print axioms rankTwo_correctsFive
end FiveLoss.Upper28
