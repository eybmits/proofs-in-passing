module

public import Choi
import Mathlib.Tactic.Ring

/-! A positive first-pair symmetric seed for two-column code projectors. -/
@[expose] public section
namespace PILoss
open Matrix
open scoped Matrix ComplexOrder

variable {ι : Type*}

def word (u v w : ι → ℂ) (i : ι × ι × ι) : ℂ :=
  u i.1 * v i.2.1 * w i.2.2

def wordProjector (u v w : ι → ℂ) := dyad (word u v w) (word u v w)

def thrice {τ : Type*} [Add τ] (x : τ) : τ := x + x + x

/-- Constant logical words receive weight one. Words whose first two
logical labels agree and whose third label differs receive weight three. -/
def binarySeed (u v : ι → ℂ) :=
  wordProjector u u u + wordProjector v v v +
    thrice (wordProjector u u v + wordProjector v v u)

def cycleSlots (M : Matrix (ι × ι × ι) (ι × ι × ι) ℂ) :
    Matrix (ι × ι × ι) (ι × ι × ι) ℂ := fun i j ↦
  M (i.2.1, i.2.2, i.1) (j.2.1, j.2.2, j.1)

theorem wordProjector_pos [Fintype ι] (u v w : ι → ℂ) : (wordProjector u v w).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star (word u v w)

theorem binarySeed_pos [Fintype ι] (u v : ι → ℂ) : (binarySeed u v).PosSemidef := by
  have h := (wordProjector_pos u u v).add (wordProjector_pos v v u)
  have hc := (wordProjector_pos u u u).add (wordProjector_pos v v v)
  exact hc.add ((h.add h).add h)

/-- Every column is fixed by the swap of the first two factors. -/
theorem binarySeed_left_symmetric (u v : ι → ℂ) (a b c : ι) (j : ι × ι × ι) :
    binarySeed u v (a,b,c) j = binarySeed u v (b,a,c) j := by
  simp [thrice, binarySeed, wordProjector, word, dyad, Matrix.add_apply, star_mul]
  ring

/-- The full permutation average equals the cyclic average because the seed
is fixed on both sides by the first pair swap. Every mixed binary word has
one cyclic placement with equal first two labels. -/
theorem binarySeed_reconstruct (u v : ι → ℂ) :
    binarySeed u v + cycleSlots (binarySeed u v) + cycleSlots (cycleSlots (binarySeed u v)) =
      thrice (tensor3 (pairSum u v) (pairSum u v) (pairSum u v)) := by
  ext i j
  simp [thrice, binarySeed, cycleSlots, wordProjector, word, tensor3, pairSum, dyad,
    Matrix.add_apply, star_mul]
  ring

theorem binarySeed_right_symmetric (u v : ι → ℂ) (i : ι × ι × ι) (a b c : ι) :
    binarySeed u v i (a,b,c) = binarySeed u v i (b,a,c) := by
  simp [thrice, binarySeed, wordProjector, word, dyad, Matrix.add_apply, star_mul]
  ring

/-- A positive first-pair symmetric seed for the third moment of *every*
two-column encoding, with the normalization written without denominators. -/
theorem exists_binary_seed [Fintype ι] [DecidableEq ι] (V : Matrix ι (Fin 2) ℂ) :
    ∃ H : Matrix (ι × ι × ι) (ι × ι × ι) ℂ, H.PosSemidef ∧
      (∀ a b c j, H (a,b,c) j = H (b,a,c) j) ∧
      (∀ i a b c, H i (a,b,c) = H i (b,a,c)) ∧
      H + cycleSlots H + cycleSlots (cycleSlots H) =
        thrice (tensor3 (V * Vᴴ) (V * Vᴴ) (V * Vᴴ)) := by
  let u := fun i ↦ V i 0
  let v := fun i ↦ V i 1
  refine ⟨binarySeed u v, binarySeed_pos u v, binarySeed_left_symmetric u v,
    binarySeed_right_symmetric u v, ?_⟩
  simpa only [u,v,pairSum_columns] using binarySeed_reconstruct u v

end PILoss
