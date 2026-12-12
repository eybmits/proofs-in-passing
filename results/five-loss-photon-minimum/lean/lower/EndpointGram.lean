import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A strictly positive Gram representation of a matrix with integer numerator. -/
namespace FiveLoss.Endpoint
open scoped Matrix ComplexOrder
open Matrix

/-- Integer accumulator used by the kernel on concrete Gram factors. -/
def isum (m : ℕ) (f : Fin m → ℤ) : ℤ := ((List.finRange m).map f).sum

private theorem isum_eq (m : ℕ) (f : Fin m → ℤ) : isum m f = ∑ i, f i := by
  change ((List.finRange m : Multiset (Fin m)).map f).sum = _
  rfl

/-- The rational block with numerator `A` and positive common denominator `den`, over ℂ. -/
noncomputable def block {m : ℕ} (den : ℤ) (A : Fin m → Fin m → ℤ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => (A i j : ℂ) / den

/-- A positive Gram matrix plus a positive multiple of the identity is strictly positive definite. -/
theorem posDef_of_integer_gram {m : ℕ} (den scale : ℤ) (A L : Fin m → Fin m → ℤ) (w : Fin m → ℤ)
    (hd : 0 < den) (hs : 0 < scale) (hw : ∀ i, 0 ≤ w i)
    (hfac : ∀ i j, scale * A i j = (if i = j then scale else 0) +
      isum m (fun k => L i k * w k * L j k)) : (block den A).PosDef := by
  let LC : Matrix (Fin m) (Fin m) ℂ := fun i j => (L i j : ℂ)
  let W : Fin m → ℂ := fun k => (w k : ℂ)
  have hW : (diagonal W).PosSemidef := PosSemidef.diagonal (fun k => by
    change (0 : ℂ) ≤ (w k : ℂ)
    rw [← Complex.ofReal_intCast, Complex.zero_le_real]
    exact_mod_cast hw k)
  have hP := hW.mul_mul_conjTranspose_same LC
  let G := LC * diagonal W * LCᴴ
  have hG : ∀ i j, G i j = ((isum m (fun k => L i k * w k * L j k) : ℤ) : ℂ) := by
    intro i j
    change ((LC * diagonal W) * LCᴴ) i j = _
    rw [mul_apply, isum_eq, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, conjTranspose_apply]
    simp [LC, W]
  have hsR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  have hsC : (scale : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hdC : (den : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have heq : block den A = (1/(den : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℂ) +
      (1/((den : ℝ)*(scale : ℝ))) • G := by
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hG]
    have he := congrArg (Int.cast (R := ℂ)) (hfac i j)
    dsimp only [block]
    simp only [Matrix.one_apply, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_intCast, Complex.ofReal_mul]
    by_cases h : i = j
    · simp [h] at he ⊢
      field_simp [hdC, hsC]
      linear_combination he
    · simp [h] at he ⊢
      field_simp [hdC, hsC]
      linear_combination he
  rw [heq]
  exact (PosDef.one.smul (one_div_pos.mpr hdR)).add_posSemidef
    (hP.smul (one_div_pos.mpr (mul_pos hdR hsR)).le)

structure Input where
  dim : ℕ
  den : ℤ
  numerator : Array (Array ℤ)

def lookup {m : ℕ} (a : Array (Array ℤ)) (i j : Fin m) : ℤ :=
  (a.getD i.val #[]).getD j.val 0

def Input.entry (p : Input) : Fin p.dim → Fin p.dim → ℤ := lookup p.numerator

def Input.Positive (p : Input) : Prop := (block p.den p.entry).PosDef

/-- Relate a Gram witness to the original numerator and denominator from the JSON payload. -/
theorem positive_of_scaled (p q : Input) (hdim : p.dim = q.dim)
    (hnz : p.den ≠ 0 ∧ q.den ≠ 0)
    (he : ∀ i j : Fin p.dim, p.entry i j * q.den = lookup q.numerator i j * p.den)
    (hp : q.Positive) : p.Positive := by
  obtain ⟨m, pd, pa⟩ := p
  obtain ⟨n, qd, qa⟩ := q
  change m = n at hdim
  subst n
  have heq : block pd (lookup pa : Fin m → Fin m → ℤ) = block qd (lookup qa) := by
    ext i j
    change (lookup pa i j : ℂ) / (pd : ℂ) = (lookup qa i j : ℂ) / (qd : ℂ)
    apply (div_eq_div_iff (by exact_mod_cast hnz.1) (by exact_mod_cast hnz.2)).mpr
    exact_mod_cast he i j
  change (block pd (lookup pa : Fin m → Fin m → ℤ)).PosDef
  rw [heq]
  exact hp

def AllPositive : List Input → Prop
  | [] => True
  | p :: ps => p.Positive ∧ AllPositive ps

/-- The trace pairing with a primal Gram factor, summed over its rows. -/
noncomputable def gramValue (p : Input) (v : Fin p.dim → Fin p.dim → ℂ) : ℝ :=
  ∑ r, (star (v r) ⬝ᵥ ((block p.den p.entry) *ᵥ (v r))).re

/-- Sum of the pairings for the seed slacks and swap multipliers. -/
noncomputable def gramBalance (v : ℕ → (p : Input) → Fin p.dim → Fin p.dim → ℂ) :
    List Input → ℕ → ℝ
  | [], _ => 0
  | p :: ps, k => gramValue p (v k p) + gramBalance v ps (k+1)

theorem balance_nonneg {ps : List Input} (hp : AllPositive ps)
    (v : ℕ → (p : Input) → Fin p.dim → Fin p.dim → ℂ) (k : ℕ) : 0 ≤ gramBalance v ps k := by
  induction ps generalizing k with
  | nil => simp [gramBalance]
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := hp
    exact add_nonneg (Finset.sum_nonneg fun r _ => hp.posSemidef.re_dotProduct_nonneg (v k p r)) (ih ht (k+1))

def validDetection (n : ℕ) (t : ℕ × ℕ × ℕ × ℚ) : Bool :=
  let (l, a, b, _) := t
  decide (l ≤ 5 ∧ a ≤ n ∧ b ≤ n ∧ a ≤ b+l ∧ b ≤ a+l ∧ l ≤ a+b)

end FiveLoss.Endpoint
