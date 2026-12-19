import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VanishingExcess
open Finset
noncomputable section

/-! Vanishing excess entropy with divergent stationary quantum memory.

See `binary_counterexample` at the end of the file. The process is specified
by its finite binary word laws. Both stationary consistency identities are
proved. The excess is the limit of adjacent-block mutual information.
The memory cost is an infimum over arbitrary finite Kraus realizations.

The proof proceeds through a finite-array test, binary Walsh cancellation,
a dyadic scale estimate, a complex Schmidt representation, arbitrary positive
ensembles, stationary instruments, an explicit register generator, and the
limits of block information and optimal memory entropy.

A complex amplitude matrix is read as a real array, using two real
coordinates per complex entry. A test is constant within each block.
For the original and truncated matrices, expectation against block masses
then becomes `mean`, and `loss` is exactly discarded squared Frobenius mass.
-/

section Cut
variable {Ω : Type*} [Fintype Ω]

def mean (a f : Ω → ℝ) : ℝ := ∑ x, f x * a x ^ 2

def loss (a b : Ω → ℝ) : ℝ := ∑ x, (a x - b x) ^ 2

theorem loss_nonneg (a b : Ω → ℝ) : 0 ≤ loss a b :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Apply finite Cauchy-Schwarz directly to the real amplitude coordinates. -/
theorem cut_test (a b f : Ω → ℝ) :
    (mean a f - mean b f) ^ 2 ≤
      loss a b * (2 * (mean a (fun x => f x ^ 2) + mean b (fun x => f x ^ 2))) := by
  have heq : mean a f - mean b f = ∑ x, (a x - b x) * (f x * (a x + b x)) := by
    unfold mean
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    ring
  rw [heq]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun x => a x - b x)
    (fun x => f x * (a x + b x))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (loss_nonneg a b)
  unfold mean
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro x _
  nlinarith [sq_nonneg (f x * (a x - b x))]

#print axioms loss_nonneg
#print axioms cut_test
end Cut

section Moments
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

def aggregate (W : ι → Ω → ℝ) (x : Ω) : ℝ := ∑ i, W i x

theorem aggregate_mean (a : Ω → ℝ) (W : ι → Ω → ℝ) :
    mean a (aggregate W) = ∑ i, mean a (W i) := by
  simp only [mean, aggregate, sum_mul]
  rw [sum_comm]

theorem aggregate_square (a : Ω → ℝ) (W : ι → Ω → ℝ) :
    mean a (fun x => aggregate W x ^ 2) =
      ∑ i, ∑ j, mean a (fun x => W i x * W j x) := by
  simp only [mean, aggregate, sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro x _
  rw [mul_comm (W j x) (W i x)]

/-- Unit-valued signs with small pair means have aggregate second moment ≤ 2m. -/
theorem sum_second_moment (a : Ω → ℝ) (W : ι → Ω → ℝ)
    (hm : 0 < (Fintype.card ι : ℝ))
    (hmass : ∑ x, a x ^ 2 ≤ 1) (hsign : ∀ i x, W i x ^ 2 = 1)
    (hpair : ∀ i j, i ≠ j →
      mean a (fun x => W i x * W j x) ≤ 1 / (Fintype.card ι : ℝ)) :
    mean a (fun x => aggregate W x ^ 2) ≤ 2 * Fintype.card ι := by
  classical
  rw [aggregate_square]
  calc
    _ ≤ ∑ _i : ι, (2 : ℝ) := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ j : ι, ((if i = j then (1 : ℝ) else 0) + 1 / (Fintype.card ι : ℝ)) := by
          apply sum_le_sum
          intro j _
          by_cases h : i = j
          · subst j
            simp only [mean, ← sq, hsign, one_mul, ↓reduceIte]
            exact hmass.trans (le_add_of_nonneg_right (div_nonneg zero_le_one hm.le))
          · simpa only [ite_eq_right h, zero_add] using hpair i j h
        _ = 2 := by
          rw [sum_add_distrib, sum_ite_eq, sum_const, card_univ, nsmul_eq_mul]
          simp only [mem_univ, ↓reduceIte, mul_one_div, div_self hm.ne']
          ring
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
/-- A compressed array with first moments at most half the prescribed bias
must omit at least m * bias² / 32 of the squared norm. -/
theorem witness_tail {a b : Ω → ℝ} {W : ι → Ω → ℝ} {bias : ℝ}
    (hm : 0 < (Fintype.card ι : ℝ)) (hbias : 0 ≤ bias)
    (ha : ∑ x, a x ^ 2 ≤ 1) (hb : ∑ x, b x ^ 2 ≤ 1)
    (hsign : ∀ i x, W i x ^ 2 = 1)
    (hmean : ∀ i, mean a (W i) = bias)
    (hsmall : ∀ i, mean b (W i) ≤ bias / 2)
    (hpairA : ∀ i j, i ≠ j →
      mean a (fun x => W i x * W j x) ≤ 1 / (Fintype.card ι : ℝ))
    (hpairB : ∀ i j, i ≠ j →
      mean b (fun x => W i x * W j x) ≤ 1 / (Fintype.card ι : ℝ)) :
    Fintype.card ι * bias ^ 2 ≤ 32 * loss a b := by
  let m := (Fintype.card ι : ℝ)
  let f := aggregate W
  have ha' : mean a f = m * bias := by
    rw [aggregate_mean]
    simp only [hmean, sum_const, card_univ, nsmul_eq_mul, m]
  have hb' : mean b f ≤ m * (bias / 2) := by
    rw [aggregate_mean]
    simpa only [card_univ, nsmul_eq_mul, m] using
      sum_le_card_nsmul univ (fun i => mean b (W i)) (bias / 2) (fun i _ => hsmall i)
  have hgap : m * bias / 2 ≤ mean a f - mean b f := by linarith
  have hsq : (m * bias / 2) ^ 2 ≤ (mean a f - mean b f) ^ 2 := by
    exact pow_le_pow_left₀ (div_nonneg (mul_nonneg hm.le hbias) (by linarith)) hgap 2
  have hseconds : 2 * (mean a (fun x => f x ^ 2) + mean b (fun x => f x ^ 2)) ≤
      8 * m := by
    have hu : mean a (fun x => f x ^ 2) ≤ 2*m :=
      sum_second_moment a W hm ha hsign hpairA
    have hv : mean b (fun x => f x ^ 2) ≤ 2*m :=
      sum_second_moment b W hm hb hsign hpairB
    linarith
  have h := (hsq.trans (cut_test a b f)).trans
    (mul_le_mul_of_nonneg_left hseconds (loss_nonneg a b))
  change m * bias ^ 2 ≤ 32 * loss a b
  apply le_of_mul_le_mul_left _ (show 0 < m from hm)
  linarith only [h]

#print axioms aggregate_mean
#print axioms aggregate_square
#print axioms sum_second_moment
#print axioms witness_tail
end Moments

section Discrepancy
variable {X Y R : Type*} [Fintype X] [Fintype Y] [Fintype R]

def gram (W : X → Y → ℝ) (x z : X) : ℝ := ∑ y, W x y * W z y

def action (W : X → Y → ℝ) (f : X → ℝ) (y : Y) : ℝ := ∑ x, f x * W x y

def pairing (W Q : X → Y → ℝ) : ℝ := ∑ x, ∑ y, W x y * Q x y

omit [Fintype X] in
theorem gram_symm (W : X → Y → ℝ) (x z : X) : gram W x z = gram W z x := by
  unfold gram
  apply sum_congr rfl
  intro y _
  exact mul_comm _ _

theorem quadratic_identity (W : X → Y → ℝ) (f : X → ℝ) :
    ∑ y, action W f y ^ 2 = ∑ x, ∑ z, gram W x z * (f x * f z) := by
  simp only [action, gram, sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  ring

theorem symmetric_amgm (c a b : ℝ) : 2 * (c * (a*b)) ≤ |c| * (a^2 + b^2) := by
  rcases le_total 0 c with hc|hc
  · rw [abs_of_nonneg hc]
    nlinarith only [mul_nonneg hc (sq_nonneg (a-b))]
  · rw [abs_of_nonpos hc]
    nlinarith only [mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg (a+b))]

/-- A row-sum estimate on the absolute Gram matrix bounds the squared action. -/
theorem gram_action (W : X → Y → ℝ) (f : X → ℝ) {L : ℝ}
    (hG : ∀ x, ∑ z, |gram W x z| ≤ L) :
    ∑ y, action W f y ^ 2 ≤ L * ∑ x, f x ^ 2 := by
  have hb : ∑ x, ∑ z, |gram W x z| * f x ^ 2 ≤ L * ∑ x, f x ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hG x) (sq_nonneg _)
  have hc : ∑ x, ∑ z, |gram W x z| * f z ^ 2 ≤ L * ∑ x, f x ^ 2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) hb
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro z _
    rw [gram_symm W z x]
  have hd : 2 * (∑ y, action W f y ^ 2) ≤
      ∑ x, ∑ z, |gram W x z| * (f x ^ 2 + f z ^ 2) := by
    rw [quadratic_identity, mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_sum]
    exact sum_le_sum fun z _ => symmetric_amgm _ _ _
  simp only [mul_add, sum_add_distrib] at hd
  linarith only [hb, hc, hd]

/-- Squared bilinear discrepancy using a factorization of Q.
This also applies to the direct real and imaginary parts of the
compressed subnormalized states and effects, without a singular basis. -/
theorem factor_test (W Q : X → Y → ℝ) (f : R → X → ℝ) (g : R → Y → ℝ)
    {L : ℝ} (hG : ∀ x, ∑ z, |gram W x z| ≤ L)
    (hfactor : ∀ x y, Q x y = ∑ r, f r x * g r y) :
    pairing W Q ^ 2 ≤
      L * (∑ r, ∑ x, f r x ^ 2) * (∑ r, ∑ y, g r y ^ 2) := by
  let u := fun p : R × Y => action W (f p.1) p.2
  let v := fun p : R × Y => g p.1 p.2
  have hex : pairing W Q = ∑ p, u p * v p := by
    rw [Fintype.sum_prod_type]
    simp only [u, v, action, pairing, hfactor, mul_sum, sum_mul]
    rw [sum_comm]
    rw [sum_comm (f := fun r y => ∑ x, f r x * W x y * g r y)]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro x _
    ring
  have hu : ∑ p, u p ^ 2 ≤ L * (∑ r, ∑ x, f r x ^ 2) := by
    rw [Fintype.sum_prod_type, mul_sum]
    exact sum_le_sum fun r _ => gram_action W (f r) hG
  have hv : ∑ p, v p ^ 2 = ∑ r, ∑ y, g r y ^ 2 := Fintype.sum_prod_type _
  rw [hex, ← hv]
  exact (sum_mul_sq_le_sq_mul_sq univ u v).trans
    (mul_le_mul_of_nonneg_right hu (sum_nonneg fun _ _ => sq_nonneg _))

#print axioms gram_symm
#print axioms quadratic_identity
#print axioms symmetric_amgm
#print axioms gram_action
#print axioms factor_test
end Discrepancy

section Frame
variable {X I C : Type*} [Fintype X] [Fintype I] [Fintype C]

/-- Diagonal data bounding the squared matrix entries.
For f take u(i,x)=A_x(ii)/λ_i and v(j,x)=A_x(jj).
For the transposed g take u(j,y)=B_y(jj) and v(i,y)=λ_i B_y(ii).
The kernel of the density matrix can be omitted. -/
structure Frame (f : (I × I × C) → X → ℝ) (w : ℝ) where
  u : I → X → ℝ
  v : I → X → ℝ
  u_nonneg : ∀ i x, 0 ≤ u i x
  u_sum : ∀ i, ∑ x, u i x ≤ 1
  v_sum : ∀ x, ∑ j, v j x ≤ w
  entries : ∀ i j x, ∑ c, f (i, j, c) x ^ 2 ≤ u i x * v j x

theorem frame_bound {w : ℝ} (hw : 0 ≤ w)
    (f : (I × I × C) → X → ℝ) (h : Frame f w) :
    ∑ r, ∑ x, f r x ^ 2 ≤ Fintype.card I * w := by
  rw [Fintype.sum_prod_type, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type]
  simp_rw [sum_comm (f := fun c x => f (i, _, c) x ^ 2)]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, h.u i x * w := by
      apply sum_le_sum
      intro x _
      calc
        _ ≤ ∑ j, h.u i x * h.v j x := sum_le_sum fun j _ => h.entries i j x
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (h.v_sum x) (h.u_nonneg i x)
    _ ≤ w := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (h.u_sum i) hw).trans (one_mul w).le

def transposeEntries (g : (I × I × C) → X → ℝ) (r : I × I × C) :=
  g (r.2.1, r.1, r.2.2)

theorem frame_bound_transpose {w : ℝ} (hw : 0 ≤ w)
    (g : (I × I × C) → X → ℝ) (h : Frame (transposeEntries g) w) :
    ∑ r, ∑ x, g r x ^ 2 ≤ Fintype.card I * w := by
  refine le_trans (le_of_eq ?_) (frame_bound hw _ h)
  simp only [Fintype.sum_prod_type, transposeEntries]
  rw [sum_comm]

#print axioms frame_bound
#print axioms frame_bound_transpose
end Frame

section Compression
variable {X Y I C D ι : Type*}
  [Fintype X] [Fintype Y] [Fintype I] [Fintype C] [Fintype D] [Fintype ι]

/-- At a spectral cut f,g are the real and imaginary parts of
A_x(ij)/√λ_i and √λ_i B_y(ij). Their inner product gives the real trace
pairing. The two frames follow from the positive 2 by 2 principal minors. -/
structure Compression (Q : X → Y → ℝ) (I C : Type*) [Fintype I] [Fintype C]
    (w : ℝ) where
  f : (I × I × C) → X → ℝ
  g : (I × I × C) → Y → ℝ
  factor : ∀ x y, Q x y = ∑ r, f r x * g r y
  states : Frame f w
  effects : Frame (transposeEntries g) w

theorem compressed_pairing (W Q : X → Y → ℝ) {L e w : ℝ}
    (cut : Compression Q I C w) (hL : 0 ≤ L) (hw : 0 ≤ w) (he : 0 ≤ e)
    (hG : ∀ x, ∑ z, |gram W x z| ≤ L)
    (hsize : L * (Fintype.card I * w) * (Fintype.card I * w) ≤ e ^ 2) :
    pairing W Q ≤ e := by
  apply le_of_sq_le_sq _ he
  refine (factor_test W Q cut.f cut.g hG cut.factor).trans ?_
  refine le_trans ?_ hsize
  have ha := frame_bound hw cut.f cut.states
  have hb := frame_bound_transpose hw cut.g cut.effects
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha hL) hb
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg hL (mul_nonneg (Nat.cast_nonneg _) hw))

def blocks (a : (X × Y) × D → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ d, a ((x,y),d) ^ 2

def onBlocks (W : X → Y → ℝ) (p : (X × Y) × D) : ℝ := W p.1.1 p.1.2

theorem blocks_mean (W : X → Y → ℝ) (a : (X × Y) × D → ℝ) :
    mean a (onBlocks W) = pairing W (blocks a) := by
  simp only [mean, Fintype.sum_prod_type, onBlocks, pairing, blocks, mul_sum]

#print axioms compressed_pairing
#print axioms blocks_mean

/-- Finite cut theorem. The hypotheses separate the sign law of the
target, the Gram estimates, and the compressed frame of the competitor. -/
theorem finite_cut (a b : (X × Y) × D → ℝ) (W : ι → X → Y → ℝ)
    {w L bias e : ℝ} (cut : Compression (blocks b) I C w)
    (hm : 0 < (Fintype.card ι : ℝ)) (hbias : 0 ≤ bias)
    (ha : ∑ p, a p ^ 2 ≤ 1) (hb : ∑ p, b p ^ 2 ≤ 1)
    (hsign : ∀ i x y, W i x y ^ 2 = 1)
    (hmean : ∀ i, pairing (W i) (blocks a) = bias)
    (hpair : ∀ i j, i ≠ j →
      pairing (fun x y => W i x y * W j x y) (blocks a) = bias ^ 2)
    (hG : ∀ i x, ∑ z, |gram (W i) x z| ≤ L)
    (hGG : ∀ i j, i ≠ j → ∀ x, ∑ z,
      |gram (fun u y => W i u y * W j u y) x z| ≤ L)
    (hL : 0 ≤ L) (hw : 0 ≤ w) (he : 0 ≤ e)
    (hsize : L * (Fintype.card I * w) * (Fintype.card I * w) ≤ e ^ 2)
    (he1 : e ≤ bias / 2) (he2 : e ≤ 1 / (Fintype.card ι : ℝ))
    (hweak : bias ^ 2 ≤ 1 / (Fintype.card ι : ℝ)) :
    Fintype.card ι * bias ^ 2 ≤ 32 * loss a b := by
  refine witness_tail (W := fun i => onBlocks (W i)) hm hbias ha hb
    (fun i p => hsign i p.1.1 p.1.2) ?_ ?_ ?_ ?_
  · intro i
    rw [blocks_mean, hmean]
  · intro i
    rw [blocks_mean]
    exact (compressed_pairing _ _ cut hL hw he (hG i) hsize).trans he1
  · intro i j h
    change mean a (onBlocks (fun x y => W i x y * W j x y)) ≤ _
    rw [blocks_mean, hpair i j h]
    exact hweak
  · intro i j h
    change mean b (onBlocks (fun x y => W i x y * W j x y)) ≤ _
    rw [blocks_mean]
    exact (compressed_pairing _ _ cut hL hw he (hGG i j h) hsize).trans he2

#print axioms finite_cut
end Compression
section Walsh
variable {K : ℕ}

abbrev Word (K : ℕ) := Fin K → Bool

def bit (x : Word K) (j : ℕ) : Bool := if h : j < K then x ⟨j,h⟩ else false

def signBit (b : Bool) : ℝ := if b then -1 else 1

def addWord (p q : Word K) : Word K := fun t => p t ^^ q t

def character (p y : Word K) : ℝ := ∏ t, if y t then signBit (p t) else 1

theorem signBit_sq (b : Bool) : signBit b ^ 2 = 1 := by
  cases b <;> simp [signBit]

theorem signBit_xor (a b : Bool) :
    signBit (a ^^ b) = signBit a * signBit b := by
  cases a <;> cases b <;> simp [signBit]

theorem character_sq (p y : Word K) : character p y ^ 2 = 1 := by
  unfold character
  rw [← prod_pow]
  apply prod_eq_one
  intro t _
  cases hy : y t <;> simp [signBit_sq]

theorem character_product (p q y : Word K) :
    character p y * character q y = character (addWord p q) y := by
  unfold character
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro t _
  cases hy : y t <;> simp [addWord, signBit_xor]

theorem character_mean_zero {p : Word K} {t : Fin K} (h : p t = true) :
    ∑ y, character p y = 0 := by
  let f := fun (i : Fin K) (b : Bool) => if b then signBit (p i) else 1
  change (∑ y : Word K, ∏ i : Fin K, f i (y i)) = 0
  rw [← Fintype.prod_sum f]
  apply prod_eq_zero (mem_univ t)
  rw [Fintype.sum_bool]
  simp [f, h, signBit]

theorem character_orthogonal {p q : Word K} (h : p ≠ q) :
    ∑ y, character p y * character q y = 0 := by
  have hc : ∃ t, p t ≠ q t := by
    by_contra ht
    apply h
    funext t
    by_contra h'
    exact ht ⟨t,h'⟩
  obtain ⟨t, ht⟩ := hc
  simp only [character_product]
  apply character_mean_zero (t := t)
  change (p t ^^ q t) = true
  cases h₁ : p t <;> cases h₂ : q t <;> simp_all

#print axioms signBit_sq
#print axioms signBit_xor
#print axioms character_sq
#print axioms character_product
#print axioms character_mean_zero
#print axioms character_orthogonal
end Walsh

section SignedRows
variable {K m : ℕ}

def signedRows (u v : Word K → ℝ) (code : Word K → Word K)
    (x y : Word K) : ℝ := u x * v y * character (code x) y

theorem signedRows_sq (u v : Word K → ℝ) (code : Word K → Word K)
    (hu : ∀ x, u x ^ 2 = 1) (hv : ∀ y, v y ^ 2 = 1) (x y : Word K) :
    signedRows u v code x y ^ 2 = 1 := by
  simp only [signedRows, mul_pow, hu, hv, character_sq, mul_one]

theorem signedRows_mul (u v a b : Word K → ℝ)
    (p q : Word K → Word K) (x y : Word K) :
    signedRows u v p x y * signedRows a b q x y =
      signedRows (fun z => u z * a z) (fun z => v z * b z)
        (fun z => addWord (p z) (q z)) x y := by
  unfold signedRows
  rw [← character_product]
  ring

theorem signedRows_orthogonal (u v : Word K → ℝ) (p : Word K → Word K)
    (hv : ∀ y, v y ^ 2 = 1) {x z : Word K} (h : p x ≠ p z) :
    gram (signedRows u v p) x z = 0 := by
  calc
    _ = u x * u z * ∑ y, character (p x) y * character (p z) y := by
      unfold gram signedRows
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      calc
        _ = u x * u z * (character (p x) y * character (p z) y) * v y ^ 2 := by ring
        _ = _ := by rw [hv, mul_one]
    _ = 0 := by rw [character_orthogonal h, mul_zero]

theorem word_card (d : ℕ) : Fintype.card (Word d) = 2 ^ d := by
  simp [Word]

theorem signedRows_gram (u v : Word K → ℝ) (p : Word K → Word K)
    (hu : ∀ x, u x ^ 2 = 1) (hv : ∀ y, v y ^ 2 = 1)
    (external : Word K → Word (K-m))
    (inj : ∀ a b, p a = p b → external a = external b → a = b) (x : Word K) :
    ∑ z, |gram (signedRows u v p) x z| ≤ (2 : ℝ)^(K-m) * 2^K := by
  classical
  let S := univ.filter (fun z => p z = p x)
  have hc : S.card ≤ 2 ^ (K-m) := by
    rw [← word_card, ← card_univ]
    apply card_le_card_of_injOn external (fun _ _ => mem_univ _)
    intro a ha b hb he
    exact inj a b (((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm) he
  have heq : ∑ z ∈ S, |gram (signedRows u v p) x z| =
      ∑ z, |gram (signedRows u v p) x z| := by
    apply sum_subset (filter_subset _ _)
    intro z hz h'
    have hne : p x ≠ p z := fun he => h' (mem_filter.mpr ⟨hz,he.symm⟩)
    rw [signedRows_orthogonal u v p hv hne, abs_zero]
  rw [← heq]
  calc
    _ ≤ ∑ _z ∈ S, (2 : ℝ) ^ K := by
      apply sum_le_sum
      intro z _
      unfold gram
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _y : Word K, (1 : ℝ) := by
          apply sum_le_sum
          intro y _
          apply le_of_sq_le_sq _ zero_le_one
          rw [sq_abs, mul_pow, signedRows_sq u v p hu hv,
            signedRows_sq u v p hu hv, one_mul, one_pow]
        _ = _ := by rw [sum_const, card_univ, word_card, nsmul_eq_mul]; simp
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith : (0 : ℝ) ≤ 2) K)
      have hh := Nat.cast_le (α := ℝ) |>.mpr hc
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh

#print axioms signedRows_sq
#print axioms signedRows_mul
#print axioms signedRows_orthogonal
#print axioms word_card
#print axioms signedRows_gram
end SignedRows

section Triangular
variable {K j k m : ℕ}

def outer (m j : ℕ) (x : Word K) (i : Fin (K-m)) : Bool :=
  if i.val ≤ j then bit x i.val else bit x (i.val+m)

def diagonal (m j : ℕ) (x : Word K) (t : Fin K) : Bool :=
  if t.val < j ∧ j ≤ t.val+m then bit x (2*j-t.val) else false

theorem bit_outside (x : Word K) (n : ℕ) (hn : K ≤ n) : bit x n = false := by
  simp [bit, Nat.not_lt.mpr hn]

theorem outer_injective {x z : Word K} (hj : j+m < K)
    (he : outer m j x = outer m j z) {n : ℕ} (hn : n ≤ j ∨ j+m < n) :
    bit x n = bit z n := by
  by_cases hu : n < K
  · rcases hn with h|h
    · have h' := congrFun he (⟨n, by omega⟩ : Fin (K-m))
      simpa only [outer, h, ↓reduceIte] using h'
    · have h' := congrFun he (⟨n-m, by omega⟩ : Fin (K-m))
      have h'' : ¬ n-m ≤ j := by omega
      simpa only [outer, h'', ↓reduceIte, Nat.sub_add_cancel (by omega : m ≤ n)] using h'
  · rw [bit_outside _ _ (by omega), bit_outside _ _ (by omega)]

theorem xor_cancel {a b c : Bool} (h : (a ^^ c) = (b ^^ c)) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Descending substitution in the triangular minor. At column t the
pivot row is 2j−t. Any later diagonal can involve only higher rows. -/
theorem triangular_injective (hj : m ≤ j) (hK : j+m < K)
    (higher : Word K → Word K)
    (hh : ∀ (x z : Word K) (t : Fin K), t.val < j →
      (∀ n, 2*j-t.val < n → bit x n = bit z n) → higher x t = higher z t)
    (x z : Word K)
    (hp : addWord (diagonal m j x) (higher x) =
          addWord (diagonal m j z) (higher z))
    (he : outer m j x = outer m j z) : x = z := by
  have hall : ∀ d n : ℕ, K ≤ n+d → bit x n = bit z n := by
    intro d
    induction d with
    | zero =>
      intro n hn
      rw [bit_outside _ _ (by omega), bit_outside _ _ (by omega)]
    | succ d ih =>
      intro n hn
      by_cases hout : n ≤ j ∨ j+m < n
      · exact outer_injective hK he hout
      let t : Fin K := ⟨2*j-n, by omega⟩
      have ht : t.val < j := by dsimp [t]; omega
      have ht' : j ≤ t.val+m := by dsimp [t]; omega
      have hid : 2*j-t.val = n := by dsimp [t]; omega
      have hh' : higher x t = higher z t := by
        apply hh x z t ht
        intro n' hn'
        exact ih n' (by omega)
      have hd := congrFun hp t
      simp only [addWord, diagonal, ht, ht', and_self, ↓reduceIte, hid, hh'] at hd
      exact xor_cancel hd
  funext i
  have h := hall K i.val (by omega)
  simpa only [bit, i.isLt, ↓reduceDIte, Fin.eta] using h

theorem single_injective (hj : m ≤ j) (hK : j+m < K) (x z : Word K)
    (hp : diagonal m j x = diagonal m j z)
    (he : outer m j x = outer m j z) : x = z :=
  triangular_injective hj hK (fun _ _ => false) (fun _ _ _ _ _ => rfl)
    x z (by rw [hp]) he

theorem pair_injective (hj : m ≤ j) (hK : j+m < K) (hjk : j < k)
    (x z : Word K)
    (hp : addWord (diagonal m j x) (diagonal m k x) =
          addWord (diagonal m j z) (diagonal m k z))
    (he : outer m j x = outer m j z) : x = z := by
  refine triangular_injective hj hK (diagonal m k) ?_ x z hp he
  intro u v t ht hv
  unfold diagonal
  rw [hv (2*k-t.val) (by omega)]

#print axioms bit_outside
#print axioms outer_injective
#print axioms xor_cancel
#print axioms triangular_injective
#print axioms single_injective
#print axioms pair_injective
end Triangular

section Witness
variable {K m : ℕ}

def endpoint (j : ℕ) (x : Word K) : ℝ := signBit (bit x j)

/-- In cut coordinates the interaction at time j is the parity of x_j,
y_j and the m products x_(2j−t) y_t for j−m ≤ t < j. -/
def testAt (m j : ℕ) : Word K → Word K → ℝ :=
  signedRows (endpoint j) (endpoint j) (diagonal m j)

def witness (i : Fin m) : Word K → Word K → ℝ := testAt m (m+i.val)

theorem endpoint_sq (j : ℕ) (x : Word K) : endpoint j x ^ 2 = 1 :=
  signBit_sq _

theorem witness_sq (i : Fin m) (x y : Word K) : witness i x y ^ 2 = 1 :=
  signedRows_sq _ _ _ (endpoint_sq _) (endpoint_sq _) _ _

theorem witness_gram (hK : 3*m ≤ K) (i : Fin m) (x : Word K) :
    ∑ z, |gram (witness i) x z| ≤ (2 : ℝ)^(K-m) * 2^K := by
  let j := m+i.val
  change ∑ z, |gram (testAt m j) x z| ≤ _
  exact signedRows_gram _ _ _ (endpoint_sq j) (endpoint_sq j) (outer m j)
    (single_injective (by dsimp [j]; omega) (by dsimp [j]; omega)) x

theorem test_product_gram {j k : ℕ}
    (hj : m ≤ j) (hK : j+m < K) (hjk : j < k) (x : Word K) :
    ∑ z, |gram (fun a b => testAt m j a b * testAt m k a b) x z| ≤
      (2 : ℝ)^(K-m) * 2^K := by
  simp only [testAt, signedRows_mul]
  have hs : ∀ a : Word K, (endpoint j a * endpoint k a)^2 = 1 := by
    intro a
    rw [mul_pow, endpoint_sq, endpoint_sq, one_mul]
  exact signedRows_gram _ _ _ hs hs (outer m j) (pair_injective hj hK hjk) x

theorem witness_product_gram (hK : 3*m ≤ K) (i j : Fin m) (hne : i ≠ j) (x : Word K) :
    ∑ z, |gram (fun a b => witness i a b * witness j a b) x z| ≤
      (2 : ℝ)^(K-m) * 2^K := by
  unfold witness
  by_cases h : i.val < j.val
  · exact test_product_gram (by omega) (by omega) (by omega) x
  · have eq : (fun a b : Word K =>
        testAt m (m+i.val) a b * testAt m (m+j.val) a b) =
        (fun a b : Word K =>
        testAt m (m+j.val) a b * testAt m (m+i.val) a b) := by
      funext a b
      exact mul_comm _ _
    rw [eq]
    exact test_product_gram (by omega) (by omega) (by omega) x

#print axioms endpoint_sq
#print axioms witness_sq
#print axioms witness_gram
#print axioms test_product_gram
#print axioms witness_product_gram
end Witness

section Binary
variable {K m : ℕ} {I C D : Type*} [Fintype I] [Fintype C] [Fintype D]

theorem size_condition {e d : ℝ} (hK : m ≤ K)
    (hsize : d ^ 2 ≤ e ^ 2 * 2 ^ m) :
    (2 : ℝ)^(K-m) * 2^K * (d * (1 / 2^K)) * (d * (1 / 2^K)) ≤ e ^ 2 := by
  have hp : (0 : ℝ) < 2 ^ m := pow_pos (by linarith) _
  have hn : (2 : ℝ) ^ K ≠ 0 := (pow_pos (by linarith : (0 : ℝ) < 2) K).ne'
  apply le_of_mul_le_mul_right _ hp
  refine le_trans (le_of_eq ?_) hsize
  calc
    _ = ((2 : ℝ)^(K-m) * 2^m) * 2^K * (d * (1 / 2^K)) * (d * (1 / 2^K)) := by ring
    _ = _ := by
      rw [← pow_add, Nat.sub_add_cancel hK]
      calc
        _ = d^2 * ((2:ℝ)^K * (1 / 2^K))^2 := by ring
        _ = d^2 := by rw [mul_one_div, div_self hn, one_pow, mul_one]

/-- At the binary cut only the two exact target moments and amplitude
factorization are still inputs. The Walsh minor bounds are now proved. -/
theorem binary_cut (a b : (Word K × Word K) × D → ℝ)
    {bias e : ℝ} (cut : Compression (blocks b) I C (1 / 2^K))
    (hK : 3*m ≤ K) (hm : 0 < (m : ℝ)) (hbias : 0 ≤ bias)
    (ha : ∑ p, a p ^ 2 ≤ 1) (hb : ∑ p, b p ^ 2 ≤ 1)
    (hmean : ∀ i : Fin m, pairing (witness i) (blocks a) = bias)
    (hpair : ∀ i j : Fin m, i ≠ j →
      pairing (fun x y => witness i x y * witness j x y) (blocks a) = bias ^ 2)
    (he : 0 ≤ e) (hsize : (Fintype.card I : ℝ) ^ 2 ≤ e ^ 2 * 2 ^ m)
    (he1 : e ≤ bias / 2) (he2 : e ≤ 1 / (m : ℝ))
    (hweak : bias ^ 2 ≤ 1 / (m : ℝ)) :
    m * bias ^ 2 ≤ 32 * loss a b := by
  have hp : (0 : ℝ) ≤ 2 := by linarith
  have hL : (0 : ℝ) ≤ 2^(K-m) * 2^K := mul_nonneg (pow_nonneg hp _) (pow_nonneg hp _)
  have hw : (0 : ℝ) ≤ 1 / 2^K := div_nonneg zero_le_one (pow_nonneg hp _)
  have h := finite_cut a b (witness (m:=m)) cut
    (by simpa only [Fintype.card_fin] using hm) hbias ha hb witness_sq
    hmean hpair (witness_gram hK) (witness_product_gram hK) hL hw he
    (size_condition (by omega : m ≤ K) hsize) he1
    (by simpa only [Fintype.card_fin] using he2)
    (by simpa only [Fintype.card_fin] using hweak)
  simpa only [Fintype.card_fin] using h

#print axioms size_condition
#print axioms binary_cut
end Binary

section BlockLaw
variable {K m : ℕ}

def joinBit (x y : Word K) (n : ℕ) : Bool :=
  if n < K then bit x n else bit y (n-K)

/-- The time pair is (j-K+b, j-b) with b from 1 to m.
Coordinates in the concatenated word use the origin at time -K. -/
def interaction (m : ℕ) (x y : Word K) (j : Fin K) : ℝ :=
  ∏ i : Fin m,
    if joinBit x y (K+j.val-(i.val+1))
    then signBit (joinBit x y (j.val+i.val+1)) else 1

def stepSign (m : ℕ) (x y : Word K) (j : Fin K) : ℝ :=
  signBit (x j) * signBit (y j) * interaction m x y j

def innovations (m : ℕ) (x y : Word K) (j : Fin K) : Bool :=
  if stepSign m x y j = -1 then true else false

theorem interaction_sq (x y : Word K) (j : Fin K) :
    interaction m x y j ^ 2 = 1 := by
  unfold interaction
  rw [← prod_pow]
  apply prod_eq_one
  intro i _
  split <;> simp [signBit_sq]

theorem stepSign_sq (x y : Word K) (j : Fin K) :
    stepSign m x y j ^ 2 = 1 := by
  simp only [stepSign, mul_pow, signBit_sq, interaction_sq, mul_one]

theorem sign_innovations (x y : Word K) (j : Fin K) :
    signBit (innovations m x y j) = stepSign m x y j := by
  unfold innovations
  split
  · next h => rw [h]; rfl
  · next h =>
      have h' := stepSign_sq (m := m) x y j
      have hp : (stepSign m x y j - 1) * (stepSign m x y j + 1) = 0 := by
        linarith only [h']
      rcases mul_eq_zero.mp hp with he|he
      · change (1:ℝ) = _
        linarith
      · exact (h (by linarith)).elim

theorem interaction_middle (x y : Word K) (j : Fin K) (hj : m ≤ j.val)
    (hj' : j.val+m < K) :
    interaction m x y j = character (diagonal m j.val x) y := by
  let S := univ.filter (fun t : Fin K => t.val < j.val ∧ j.val ≤ t.val+m)
  let A := fun t : Fin K => if y t then signBit (diagonal m j.val x t) else 1
  have he : ∏ t ∈ S, A t = character (diagonal m j.val x) y := by
    apply prod_subset (filter_subset _ _)
    intro t ht hn
    have hu : ¬ (t.val < j.val ∧ j.val ≤ t.val+m) :=
      fun h => hn (mem_filter.mpr ⟨ht,h⟩)
    have hd : diagonal m j.val x t = false := by rw [diagonal, ite_eq_right hu]
    simp [A, hd, signBit]
  rw [← he]
  let idx := fun i : Fin m => (⟨j.val-(i.val+1), by omega⟩ : Fin K)
  unfold interaction
  refine prod_bij (fun i _ => idx i) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _, by dsimp [idx]; omega⟩
  · intro i _ l _ hil
    apply Fin.ext
    have h := congrArg Fin.val hil
    dsimp [idx] at h
    omega
  · intro t ht
    obtain ⟨ht₁, ht₂⟩ := (mem_filter.mp ht).2
    refine ⟨⟨j.val-(t.val+1), by omega⟩, mem_univ _, ?_⟩
    apply Fin.ext
    dsimp [idx]
    omega
  · intro i _
    have h1 : joinBit x y (K+j.val-(i.val+1)) = y (idx i) := by
      have hgt : ¬ K+j.val-(i.val+1) < K := by omega
      simp only [joinBit, hgt, ↓reduceIte]
      rw [show K+j.val-(i.val+1)-K = (idx i).val by dsimp [idx]; omega]
      simp [bit]
    have h2 : joinBit x y (j.val+i.val+1) = diagonal m j.val x (idx i) := by
      have hlt : j.val+i.val+1 < K := by omega
      have hidx : (idx i).val < j.val ∧ j.val ≤ (idx i).val + m := by
        dsimp [idx]; omega
      rw [joinBit, ite_eq_left_iff.mpr (fun hn => (hn hlt).elim)]
      rw [diagonal, ite_eq_left_iff.mpr (fun hn => (hn hidx).elim)]
      rw [show 2*j.val-(idx i).val = j.val+i.val+1 by dsimp [idx]; omega]
    rw [h1,h2]

def middle (hK : 3*m ≤ K) (i : Fin m) : Fin K := ⟨m+i.val, by omega⟩

theorem middle_inj (hK : 3*m ≤ K) : Function.Injective (middle hK) := by
  intro i j h
  have he := congrArg Fin.val h
  dsimp [middle] at he
  omega

theorem witness_innovations (hK : 3*m ≤ K) (i : Fin m) (x y : Word K) :
    witness i x y = signBit (innovations m x y (middle hK i)) := by
  rw [sign_innovations, stepSign, interaction_middle x y _
    (by dsimp [middle]; omega) (by dsimp [middle]; omega)]
  simp [witness, testAt, signedRows, endpoint, bit, middle, show m+i.val < K by omega]

#print axioms interaction_sq
#print axioms stepSign_sq
#print axioms sign_innovations
#print axioms interaction_middle
#print axioms middle_inj
#print axioms witness_innovations

theorem signBit_inj : Function.Injective signBit := by
  intro u v h
  cases u <;> cases v <;> simp [signBit] at * <;> linarith

theorem sq_one_ne_zero {s : ℝ} (h : s ^ 2 = 1) : s ≠ 0 := by
  intro he
  rw [he] at h
  linarith

theorem interaction_prefix (hK : m < K) (x y z : Word K) (j : Fin K)
    (hy : ∀ t : Fin K, t.val < j.val → y t = z t) :
    interaction m x y j = interaction m x z j := by
  have hc : ∀ n : ℕ, n < K+j.val → joinBit x y n = joinBit x z n := by
    intro n hn
    by_cases h : n < K
    · simp only [joinBit, h, ↓reduceIte]
    · have h' : n-K < K := by omega
      simp only [joinBit, h, ↓reduceIte, bit, h', ↓reduceDIte]
      exact hy _ (by dsimp; omega)
  apply prod_congr rfl
  intro i _
  rw [hc _ (by omega), hc _ (by omega)]

theorem innovations_forward (hK : m < K) (x : Word K) :
    Function.Bijective (innovations m x) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro y z he
  have hall : ∀ n : ℕ, ∀ j : Fin K, j.val < n → y j = z j := by
    intro n
    induction n with
    | zero => intro j h; omega
    | succ n ih =>
      intro j hj
      have hc : stepSign m x y j = stepSign m x z j := by
        rw [← sign_innovations, ← sign_innovations, he]
      have hp := interaction_prefix hK x y z j (fun t ht => ih t (by omega))
      unfold stepSign at hc
      rw [hp] at hc
      have hd := mul_right_cancel₀ (sq_one_ne_zero (interaction_sq x z j)) hc
      exact signBit_inj (mul_left_cancel₀ (sq_one_ne_zero (signBit_sq _)) hd)
  exact funext fun j => hall K j j.isLt

theorem interaction_suffix (hK : m < K) (x z y : Word K) (j : Fin K)
    (hx : ∀ t : Fin K, j.val < t.val → x t = z t) :
    interaction m x y j = interaction m z y j := by
  have hc : ∀ n : ℕ, j.val < n → joinBit x y n = joinBit z y n := by
    intro n hn
    by_cases h : n < K
    · simp only [joinBit, h, ↓reduceIte, bit, ↓reduceDIte]
      exact hx _ hn
    · simp only [joinBit, h, ↓reduceIte]
  apply prod_congr rfl
  intro i _
  rw [hc _ (by omega), hc _ (by omega)]

theorem innovations_backward (hK : m < K) (y : Word K) :
    Function.Bijective (fun x => innovations m x y) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x z he
  change innovations m x y = innovations m z y at he
  have hall : ∀ n : ℕ, ∀ j : Fin K, K ≤ j.val+n → x j = z j := by
    intro n
    induction n with
    | zero => intro j h; omega
    | succ n ih =>
      intro j hj
      have hc : stepSign m x y j = stepSign m z y j := by
        rw [← sign_innovations, ← sign_innovations, he]
      have hp := interaction_suffix hK x z y j (fun t ht => ih t (by omega))
      unfold stepSign at hc
      rw [hp] at hc
      have hd := mul_right_cancel₀ (sq_one_ne_zero (interaction_sq z y j)) hc
      exact signBit_inj (mul_right_cancel₀ (sq_one_ne_zero (signBit_sq _)) hd)
  exact funext fun j => hall K j (by omega)

#print axioms signBit_inj
#print axioms sq_one_ne_zero
#print axioms interaction_prefix
#print axioms innovations_forward
#print axioms interaction_suffix
#print axioms innovations_backward
end BlockLaw

section Probabilities
variable {K m : ℕ}

def weight (bias : ℝ) (b : Bool) : ℝ := (1 + bias * signBit b) / 2

def productLaw (bias : ℝ) (z : Word K) : ℝ := ∏ t, weight bias (z t)

/-- Exact 2K-block distribution. The initial register is uniform. -/
def law (m : ℕ) (bias : ℝ) (x y : Word K) : ℝ :=
  (1 / 2^K) * productLaw bias (innovations m x y)

theorem weight_pos {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1) (b : Bool) :
    0 < weight bias b := by
  cases b <;> simp only [weight,signBit,Bool.false_eq_true,↓reduceIte] <;> linarith

theorem law_pos {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1) (x y : Word K) :
    0 < law m bias x y := by
  apply mul_pos (div_pos zero_lt_one (pow_pos (by linarith) K))
  exact prod_pos fun _ _ => weight_pos hb hu _

theorem product_moment (bias : ℝ) (S : Finset (Fin K)) :
    ∑ z : Word K, (∏ t ∈ S, signBit (z t)) * productLaw bias z = bias ^ S.card := by
  let f := fun (t : Fin K) (b : Bool) =>
    (if t ∈ S then signBit b else 1) * weight bias b
  have hf : ∀ t, ∑ b, f t b = if t ∈ S then bias else 1 := by
    intro t
    rw [Fintype.sum_bool]
    by_cases h : t ∈ S <;> simp [h,f,weight,signBit] <;> ring
  calc
    _ = ∑ z : Word K, ∏ t, f t (z t) := by
      apply sum_congr rfl
      intro z _
      dsimp [f]
      rw [prod_mul_distrib, prod_ite_mem_eq]
      rfl
    _ = ∏ t, ∑ b, f t b := (Fintype.prod_sum f).symm
    _ = _ := by
      simp only [hf]
      rw [prod_ite_mem_eq, prod_const]

theorem product_normalized (K : ℕ) (bias : ℝ) :
    ∑ z : Word K, productLaw bias z = 1 := by
  simpa using product_moment bias (∅ : Finset (Fin K))

theorem law_row (hK : m < K) (bias : ℝ) (x : Word K) :
    ∑ y, law m bias x y = 1 / 2^K := by
  unfold law
  rw [← mul_sum, Fintype.sum_bijective _ (innovations_forward hK x)
    _ (productLaw bias) (fun _ => rfl), product_normalized, mul_one]

theorem law_column (hK : m < K) (bias : ℝ) (y : Word K) :
    ∑ x, law m bias x y = 1 / 2^K := by
  unfold law
  rw [← mul_sum, Fintype.sum_bijective _ (innovations_backward hK y)
    _ (productLaw bias) (fun _ => rfl), product_normalized, mul_one]

theorem uniform_sum (K : ℕ) (b : ℝ) :
    ∑ _x : Word K, (1 / (2 : ℝ)^K) * b = b := by
  rw [sum_const, card_univ, word_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, mul_one_div, div_self, one_mul]
  exact (pow_pos (by linarith : (0 : ℝ) < 2) K).ne'

theorem law_normalized (hK : m < K) (bias : ℝ) :
    ∑ x : Word K, ∑ y, law m bias x y = 1 := by
  simp only [law_row hK]
  simpa only [mul_one] using uniform_sum K 1

/-- Every subset moment of the innovation law, including all boundary signs. -/
theorem law_moment (hK : m < K) (bias : ℝ) (S : Finset (Fin K)) :
    pairing (fun x y => ∏ t ∈ S, signBit (innovations m x y t))
      (law m bias) = bias ^ S.card := by
  refine Eq.trans ?_ (uniform_sum K (bias ^ S.card))
  unfold pairing
  apply sum_congr rfl
  intro x _
  let f := fun z : Word K => (∏ t ∈ S, signBit (z t)) * productLaw bias z
  calc
    _ = (1 / (2 : ℝ)^K) * ∑ z, f z := by
      rw [mul_sum]
      apply Fintype.sum_bijective _ (innovations_forward hK x)
      intro y
      unfold law
      dsimp [f]
      ring
    _ = _ := by rw [show ∑ z, f z = bias ^ S.card from product_moment bias S]

theorem law_first (hK : 3*m ≤ K) (bias : ℝ) (i : Fin m) :
    pairing (witness i) (law m bias (K:=K)) = bias := by
  have he : witness (K:=K) i =
      fun x y => ∏ t ∈ ({middle hK i} : Finset (Fin K)), signBit (innovations m x y t) := by
    funext x y
    rw [prod_singleton, witness_innovations hK]
  have hi := i.isLt
  rw [he, law_moment (by omega : m < K), card_singleton, pow_one]

theorem law_second (hK : 3*m ≤ K) (bias : ℝ) (i j : Fin m) (hne : i ≠ j) :
    pairing (fun x y => witness i x y * witness j x y) (law m bias (K:=K)) = bias ^ 2 := by
  have hu : middle hK i ∉ ({middle hK j} : Finset (Fin K)) := by
    intro h
    exact hne (middle_inj hK (mem_singleton.mp h))
  have he : (fun x y : Word K => witness i x y * witness j x y) =
      fun x y => ∏ t ∈ insert (middle hK i) ({middle hK j} : Finset (Fin K)),
        signBit (innovations m x y t) := by
    funext x y
    rw [prod_insert hu, prod_singleton, witness_innovations hK, witness_innovations hK]
  rw [he, law_moment (by omega : m < K), card_insert_of_notMem hu, card_singleton]

#print axioms weight_pos
#print axioms law_pos
#print axioms product_moment
#print axioms product_normalized
#print axioms law_row
#print axioms law_column
#print axioms uniform_sum
#print axioms law_normalized
#print axioms law_moment
#print axioms law_first
#print axioms law_second
end Probabilities

section MeasuredCut
variable {K m : ℕ} {I C D : Type*} [Fintype I] [Fintype C] [Fintype D]

theorem block_mass (a : (Word K × Word K) × D → ℝ) :
    ∑ p, a p ^ 2 = ∑ x, ∑ y, blocks a x y := by
  simp only [blocks, Fintype.sum_prod_type]

/-- End-to-end finite-array statement for the explicit law. The exact
model contributes its amplitudes a and a spectral truncation b with a
compressed state/effect frame. No target moment or rank inputs remain. -/
theorem binary_loss (a b : (Word K × Word K) × D → ℝ)
    {bias e : ℝ} (cut : Compression (blocks b) I C (1 / 2^K))
    (hK : 3*m ≤ K) (hm : 0 < m) (hbias : 0 ≤ bias)
    (hP : blocks a = law m bias) (hb : ∑ p, b p ^ 2 ≤ 1)
    (he : 0 ≤ e) (hsize : (Fintype.card I : ℝ) ^ 2 ≤ e ^ 2 * 2 ^ m)
    (he1 : e ≤ bias / 2) (he2 : e ≤ 1 / (m : ℝ))
    (hweak : bias ^ 2 ≤ 1 / (m : ℝ)) :
    m * bias ^ 2 ≤ 32 * loss a b := by
  have ha : ∑ p, a p ^ 2 ≤ 1 := by
    rw [block_mass, hP, law_normalized (by omega : m < K)]
  refine binary_cut a b cut hK (Nat.cast_pos.mpr hm) hbias ha hb ?_ ?_ he hsize he1 he2 hweak
  · rw [hP]
    exact law_first hK bias
  · rw [hP]
    exact law_second hK bias

#print axioms block_mass
#print axioms binary_loss
end MeasuredCut

section Entropy
variable {J : Type*} [Fintype J]

def entropyBits (lam : J → ℝ) : ℝ := ∑ j, lam j * (- Real.logb 2 (lam j))

def thinMass (lam : J → ℝ) (s : ℕ) : ℝ :=
  ∑ j, if lam j ≤ 1 / 2^s then lam j else 0

def heavyCount (lam : J → ℝ) (s : ℕ) : ℕ :=
  (univ.filter (fun j => (1 : ℝ) / 2^s < lam j)).card

theorem heavy_bound (lam : J → ℝ) (s : ℕ) (h0 : ∀ j, 0 ≤ lam j)
    (h1 : ∑ j, lam j = 1) : (heavyCount lam s : ℝ) ≤ 2 ^ s := by
  let S := univ.filter (fun j => (1 : ℝ) / 2^s < lam j)
  have he : ∑ _j ∈ S, (1 : ℝ) / 2^s ≤ 1 := by
    refine le_trans (b := ∑ j ∈ S, lam j) ?_ ?_
    · exact sum_le_sum fun j hj => (mem_filter.mp hj).2.le
    · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => h0 j)).trans h1.le
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one] at he
  simpa only [one_mul, heavyCount, S] using (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ s)).mp he

theorem thin_entropy (lam : J → ℝ) (s : ℕ) (h0 : ∀ j, 0 ≤ lam j)
    (h1 : ∑ j, lam j = 1) :
    s * thinMass lam s ≤ entropyBits lam := by
  have two : (1 : ℝ) < 2 := by norm_num
  have hlog : Real.logb 2 (1 / (2 : ℝ)^s) = -(s : ℝ) := by
    have hg : Real.logb 2 2 = 1 := div_self (Real.log_pos two).ne'
    rw [one_div, Real.logb_inv, Real.logb_pow, hg, mul_one]
  unfold thinMass entropyBits
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have hu : lam j ≤ 1 := (single_le_sum (fun j _ => h0 j) (mem_univ j)).trans h1.le
  split
  · next hj =>
      rcases (h0 j).eq_or_lt with hz|hp
      · rw [← hz, mul_zero, zero_mul]
      · have hb := Real.logb_le_logb_of_le two hp hj
        rw [hlog] at hb
        rw [mul_comm (s : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  · rw [mul_zero]
    exact mul_nonneg (h0 j) (neg_nonneg.mpr (Real.logb_nonpos two (h0 j) hu))

#print axioms heavy_bound
#print axioms thin_entropy
end Entropy

section Information
variable {K m : ℕ}

def information (P : Word K → Word K → ℝ) : ℝ :=
  ∑ x, ∑ y, P x y * Real.logb 2 (P x y / ((∑ z, P x z) * (∑ z, P z y)))

theorem law_ratio (bias : ℝ) (x y : Word K) :
    law m bias x y / ((1 / 2^K) * (1 / 2^K)) =
      ∏ t, (1 + bias * signBit (innovations m x y t)) := by
  simp only [law, productLaw, weight, prod_div_distrib, prod_const,
    card_univ, Fintype.card_fin]
  field_simp

theorem log_law_ratio (x y : Word K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1) :
    Real.log (law m bias x y / ((1 / 2^K) * (1 / 2^K))) ≤
      ∑ t, bias * signBit (innovations m x y t) := by
  have hp : ∀ t, 0 < 1 + bias * signBit (innovations m x y t) := by
    intro t
    have h := weight_pos hb hu (innovations m x y t)
    unfold weight at h
    linarith
  rw [law_ratio, Real.log_prod (fun t _ => (hp t).ne')]
  exact sum_le_sum fun t _ => by linarith only [Real.log_le_sub_one_of_pos (hp t)]

theorem info_as_sum (hK : m < K) (bias : ℝ) :
    information (law m bias (K:=K)) * Real.log 2 =
      ∑ x : Word K, ∑ y, law m bias x y *
        Real.log (law m bias x y / ((1 / 2^K) * (1 / 2^K))) := by
  have ht := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  simp only [information, sum_mul, law_row hK, law_column hK, Real.logb,
    mul_assoc, div_mul_cancel₀ _ ht]

theorem information_upper (hK : m < K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1) :
    information (law m bias (K:=K)) * Real.log 2 ≤ K * bias ^ 2 := by
  rw [info_as_sum hK]
  calc
    _ ≤ ∑ x : Word K, ∑ y,
        law m bias x y * (∑ t, bias * signBit (innovations m x y t)) := by
      exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (log_law_ratio x y hb hu) (law_pos hb hu x y).le
    _ = ∑ t : Fin K, bias *
        pairing (fun x y => signBit (innovations m x y t)) (law m bias) := by
      simp only [pairing, mul_sum]
      rw [sum_comm (f := fun t x => ∑ y, bias * (signBit (innovations m x y t) * law m bias x y))]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro y _
      ring
    _ = ∑ _t : Fin K, bias ^ 2 := by
      apply sum_congr rfl
      intro t _
      have h := law_moment hK bias {t}
      simp only [prod_singleton, card_singleton, pow_one] at h
      rw [h, sq]
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem rel_ent_scalar {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p/q) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [← inv_div, Real.log_inv] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  rw [inv_div, mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at hh
  linarith

theorem information_lower (hK : m < K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1) :
    0 ≤ information (law m bias (K:=K)) := by
  apply nonneg_of_mul_nonneg_left _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  rw [info_as_sum hK]
  calc
    (0:ℝ) = ∑ x : Word K, ∑ y,
        (law m bias x y - (1 / 2^K) * (1 / 2^K)) := by
      simp only [sum_sub_distrib, law_row hK, uniform_sum, sub_self, sum_const_zero]
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ =>
      rel_ent_scalar (law_pos hb hu x y) (by positivity)

#print axioms law_ratio
#print axioms log_law_ratio
#print axioms info_as_sum
#print axioms information_upper
#print axioms rel_ent_scalar
#print axioms information_lower
end Information

section Dyadic

def width (s : ℕ) : ℕ := 2 ^ (4*s)
def depth (s : ℕ) : ℕ := 2 ^ (4*s-3)
def tilt (s : ℕ) : ℝ := 1 / 2 ^ (3*s)
def tolerance (s : ℕ) : ℝ := 1 / 2 ^ (5*s)

theorem width_depth (s : ℕ) (hs : 0 < s) : width s = 8 * depth s := by
  unfold width depth
  rw [show (8:ℕ) = 2^3 by norm_num, ← pow_add, show 3+(4*s-3)=4*s by omega]

theorem width_ge (s : ℕ) : 16 * s ≤ width s := by
  unfold width
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [Nat.mul_succ 4, pow_add, show (2:ℕ)^4 = 16 by norm_num]
    have hp := Nat.two_pow_pos (4*s)
    omega

theorem tol_pos (s : ℕ) : 0 < tolerance s := by unfold tolerance; positivity
theorem tilt_pos (s : ℕ) : 0 < tilt s := by unfold tilt; positivity
theorem tilt_lt (s : ℕ) (hs : 0 < s) : tilt s < 1 := by
  unfold tilt
  apply (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(3*s))).mpr
  rw [one_mul]
  exact one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (by omega)

theorem tol_half (s : ℕ) (hs : 0 < s) : tolerance s ≤ tilt s / 2 := by
  unfold tolerance tilt
  rw [div_div]
  rw [← pow_succ]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))

theorem tol_width (s : ℕ) : tolerance s ≤ 1 / (width s : ℝ) := by
  unfold tolerance width
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))

theorem tilt_weak (s : ℕ) : tilt s ^ 2 ≤ 1 / (width s : ℝ) := by
  unfold tilt width
  rw [Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, ← pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))

theorem dyadic_size (s : ℕ) (hs : 0 < s) (d : ℝ) (hd : 0 ≤ d)
    (hle : d ≤ 2 ^ depth s) : d ^ 2 ≤ tolerance s ^ 2 * 2 ^ width s := by
  have hb : 2 * depth s + 10*s ≤ width s := by
    have hu := width_depth s hs
    have hv := width_ge s
    omega
  refine (pow_le_pow_left₀ hd hle 2).trans ?_
  unfold tolerance
  rw [div_pow, one_pow, one_div, inv_mul_eq_div]
  apply (le_div_iff₀ (by positivity : 0 < ((2:ℝ)^(5*s))^2)).mpr
  rw [← pow_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)

theorem scale_identity (s : ℕ) :
    (width s : ℝ) * tilt s ^ 2 = 1 / 2 ^ (2*s) := by
  unfold width tilt
  rw [Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow, ← pow_mul,
    show 3*s*2=4*s+2*s by omega, pow_add]
  field_simp

theorem depth_identity (s : ℕ) (hs : 0 < s) :
    (depth s : ℝ) * ((width s : ℝ) * tilt s ^ 2) = 2 ^ (2*s) / 8 := by
  have he : (width s : ℝ) = 8 * (depth s : ℝ) := by
    rw [width_depth s hs, Nat.cast_mul, Nat.cast_ofNat]
  rw [scale_identity, show (depth s : ℝ) = (width s : ℝ) / 8 by linarith only [he]]
  unfold width
  rw [Nat.cast_pow, Nat.cast_ofNat, show 4*s=2*s+2*s by omega, pow_add]
  field_simp

#print axioms width_depth
#print axioms width_ge
#print axioms tol_pos
#print axioms tilt_pos
#print axioms tilt_lt
#print axioms tol_half
#print axioms tol_width
#print axioms tilt_weak
#print axioms dyadic_size
#print axioms scale_identity
#print axioms depth_identity
end Dyadic

section Separation
variable {K : ℕ} {I C D J : Type*}
  [Fintype I] [Fintype C] [Fintype D] [Fintype J]

/-- Every spectral truncation with the finite-array properties of an
exact model must have growing spectral entropy at vanishing block information.
Choose the head with eigenvalues strictly greater than 2^(-depth s). -/
theorem dyadic_separation (s : ℕ) (hs : 0 < s) (hK : K = 3 * width s)
    (a b : (Word K × Word K) × D → ℝ)
    (lam : J → ℝ) (h0 : ∀ j, 0 ≤ lam j) (h1 : ∑ j, lam j = 1)
    (hP : blocks a = law (width s) (tilt s)) (hb : ∑ p, b p ^ 2 ≤ 1)
    (cut : Compression (blocks b) I C (1 / 2^K))
    (hcount : Fintype.card I ≤ heavyCount lam (depth s))
    (hloss : loss a b = thinMass lam (depth s)) :
    0 ≤ information (blocks a) ∧
    information (blocks a) * Real.log 2 ≤ 3 / 2^(2*s) ∧
    2^(2*s) / 256 ≤ entropyBits lam := by
  have hm : 0 < width s := Nat.two_pow_pos _
  have hk : width s < K := by omega
  have hp := tilt_pos s
  have hu := tilt_lt s hs
  refine ⟨?_, ?_, ?_⟩
  · rw [hP]
    exact information_lower hk hp.le hu
  · rw [hP]
    refine (information_upper hk hp.le hu).trans (le_of_eq ?_)
    rw [hK, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, scale_identity]
    ring
  · have hdim := (Nat.cast_le (α:=ℝ) |>.mpr hcount).trans
      (heavy_bound lam (depth s) h0 h1)
    have hcut := binary_loss a b cut hK.ge hm hp.le hP hb (tol_pos s).le
      (dyadic_size s hs _ (Nat.cast_nonneg _) hdim)
      (tol_half s hs) (tol_width s) (tilt_weak s)
    have h := mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg (α:=ℝ) (depth s))
    rw [depth_identity s hs, hloss] at h
    linarith only [h, thin_entropy lam (depth s) h0 h1]

#print axioms dyadic_separation
end Separation

section Amplitudes
open scoped ComplexConjugate

variable {X Y I A B : Type*}
  [Fintype X] [Fintype Y] [Fintype I] [Fintype A] [Fintype B]

def coord (z : ℂ) (c : Bool) : ℝ := if c then z.re else z.im

theorem coord_sq (z : ℂ) : ∑ c, coord z c ^ 2 = Complex.normSq z := by
  rw [Fintype.sum_bool, Complex.normSq_apply]
  simp [coord,sq]

theorem coord_sub (z w : ℂ) (c : Bool) : coord z c - coord w c = coord (z-w) c := by
  cases c <;> simp [coord]

theorem coord_product (z w : ℂ) : ∑ c, coord z c * coord w c = (z * conj w).re := by
  rw [Fintype.sum_bool]
  simp [coord, Complex.mul_re]

theorem normSq_sum (z : I → ℂ) :
    Complex.normSq (∑ i, z i) = ∑ i, ∑ j, (conj (z i) * z j).re := by
  rw [← Complex.ofReal_re (Complex.normSq _), Complex.normSq_eq_conj_mul_self]
  simp only [map_sum, sum_mul, mul_sum, Complex.re_sum]
  rw [sum_comm]


def energy (u : A → ℂ) : ℝ := ∑ a, Complex.normSq (u a)

def overlap (u v : A → ℂ) : ℂ := ∑ a, conj (u a) * v a

theorem energy_nonneg (u : A → ℂ) : 0 ≤ energy u :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem overlap_self (u : A → ℂ) : overlap u u = ↑(energy u) := by
  simp only [overlap, energy, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]

theorem overlap_bound (u v : A → ℂ) :
    Complex.normSq (overlap u v) ≤ energy u * energy v := by
  rw [← Complex.sq_norm, overlap]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le univ (fun a => conj (u a) * v a)) 2
  simp only [norm_mul, Complex.norm_conj] at h
  refine h.trans ?_
  simpa only [energy, Complex.sq_norm] using
    sum_mul_sq_le_sq_mul_sq univ (fun a => ‖u a‖) (fun a => ‖v a‖)

/-- An isometry whose i-th column consists of all blocks U i x. -/
def IsometryFamily (U : I → X → A → ℂ) : Prop :=
  (∀ i, ∑ x, energy (U i x) = 1) ∧
  (∀ i j, i ≠ j → ∑ x, overlap (U i x) (U j x) = 0)

def psi (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (x : X) (y : Y) (ab : A × B) : ℂ :=
  ∑ i, (c i : ℂ) * U i x ab.1 * conj (V i y ab.2)

def amplitude (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (p : (X × Y) × ((A × B) × Bool)) : ℝ :=
  coord (psi c U V p.1.1 p.1.2 p.2.1) p.2.2

def distribution (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (x : X) (y : Y) : ℝ := energy (psi c U V x y)

omit [Fintype X] [Fintype Y] in
theorem amplitude_blocks (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ) :
    blocks (amplitude c U V) = distribution c U V := by
  funext x y
  unfold blocks amplitude
  rw [Fintype.sum_prod_type]
  simp only [coord_sq]
  rfl

theorem term_overlap (a b : ℝ) (u v : A → ℂ) (w z : B → ℂ) :
    ∑ p : A × B,
      (conj ((a:ℂ) * u p.1 * conj (w p.2)) * ((b:ℂ) * v p.1 * conj (z p.2))).re =
    (a*b) * (overlap u v * conj (overlap w z)).re := by
  rw [← Complex.re_ofReal_mul, Complex.ofReal_mul, Fintype.sum_prod_type]
  unfold overlap
  rw [map_sum, sum_mul]
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply, mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  ring

omit [Fintype X] [Fintype Y] in
theorem distribution_expand (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (x : X) (y : Y) :
    distribution c U V x y =
      ∑ i, ∑ j, (c i * c j) * (overlap (U i x) (U j x) * conj (overlap (V i y) (V j y))).re := by
  unfold distribution energy psi
  simp only [normSq_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact term_overlap _ _ _ _ _ _

omit [Fintype X] [Fintype Y] in
theorem distribution_flip (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (x : X) (y : Y) :
    distribution c U V x y = distribution c V U y x := by
  rw [distribution_expand, distribution_expand]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

omit [Fintype I] [Fintype X] in
theorem pair_row [DecidableEq I] (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (hV : IsometryFamily V) (x : X) (i j : I) :
    ∑ y, (c i * c j) * (overlap (U i x) (U j x) * conj (overlap (V i y) (V j y))).re =
      if i = j then c i ^ 2 * energy (U i x) else 0 := by
  rw [← mul_sum, ← Complex.re_sum, ← mul_sum, ← map_sum]
  by_cases h : i = j
  · subst j
    simp only [overlap_self, ← Complex.ofReal_sum, hV.1, Complex.ofReal_one,
      map_one, mul_one, Complex.ofReal_re, ↓reduceIte, sq]
  · rw [hV.2 i j h, map_zero, mul_zero, Complex.zero_re, mul_zero, ite_eq_right h]


omit [Fintype X] in
theorem distribution_row (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (hV : IsometryFamily V) (x : X) :
    ∑ y, distribution c U V x y = ∑ i, c i ^ 2 * energy (U i x) := by
  classical
  simp only [distribution_expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [pair_row c U V hV, sum_ite_eq, mem_univ, ↓reduceIte]

omit [Fintype Y] in
theorem distribution_column (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (hU : IsometryFamily U) (y : Y) :
    ∑ x, distribution c U V x y = ∑ i, c i ^ 2 * energy (V i y) := by
  simp only [distribution_flip c U V]
  exact distribution_row c V U hU y

theorem distribution_sum (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (hU : IsometryFamily U) (hV : IsometryFamily V) :
    ∑ x, ∑ y, distribution c U V x y = ∑ i, c i ^ 2 := by
  simp only [distribution_row c U V hV]
  rw [sum_comm]
  simp only [← mul_sum, hU.1, mul_one]

theorem amplitude_sum (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (hU : IsometryFamily U) (hV : IsometryFamily V) :
    ∑ p, amplitude c U V p ^ 2 = ∑ i, c i ^ 2 := by
  refine Eq.trans ?_ (distribution_sum c U V hU hV)
  rw [← amplitude_blocks]
  simp only [Fintype.sum_prod_type, blocks]


def leftFactor (c : I → ℝ) (U : I → X → A → ℂ) (r : I × I × Bool) (x : X) : ℝ :=
  c r.2.1 * coord (overlap (U r.1 x) (U r.2.1 x)) r.2.2

def rightFactor (c : I → ℝ) (V : I → Y → B → ℂ) (r : I × I × Bool) (y : Y) : ℝ :=
  c r.1 * coord (overlap (V r.1 y) (V r.2.1 y)) r.2.2

omit [Fintype X] [Fintype Y] in
theorem amplitude_factor (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (x : X) (y : Y) :
    blocks (amplitude c U V) x y =
      ∑ r, leftFactor c U r x * rightFactor c V r y := by
  rw [amplitude_blocks, distribution_expand]
  simp only [Fintype.sum_prod_type, leftFactor, rightFactor]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← coord_product, mul_sum]
  apply sum_congr rfl
  intro t _
  ring


def amplitudeCompression (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (hU : IsometryFamily U) (hV : IsometryFamily V) {w : ℝ}
    (hu : ∀ x, ∑ i, c i ^ 2 * energy (U i x) ≤ w)
    (hv : ∀ y, ∑ i, c i ^ 2 * energy (V i y) ≤ w) :
    Compression (blocks (amplitude c U V)) I Bool w where
  f := leftFactor c U
  g := rightFactor c V
  factor := amplitude_factor c U V
  states :=
    { u := fun i x => energy (U i x)
      v := fun j x => c j ^ 2 * energy (U j x)
      u_nonneg := fun _ _ => energy_nonneg _
      u_sum := fun i => (hU.1 i).le
      v_sum := hu
      entries := by
        intro i j x
        simp only [leftFactor, mul_pow, ← mul_sum, coord_sq]
        refine (mul_le_mul_of_nonneg_left (overlap_bound _ _) (sq_nonneg _)).trans ?_
        exact le_of_eq (by ring) }
  effects :=
    { u := fun j y => energy (V j y)
      v := fun i y => c i ^ 2 * energy (V i y)
      u_nonneg := fun _ _ => energy_nonneg _
      u_sum := fun i => (hV.1 i).le
      v_sum := hv
      entries := by
        intro j i y
        simp only [transposeEntries, rightFactor, mul_pow, ← mul_sum, coord_sq]
        refine (mul_le_mul_of_nonneg_left (overlap_bound _ _) (sq_nonneg _)).trans ?_
        exact le_of_eq (by ring) }

omit [Fintype I] in
theorem isometry_restrict (p : I → Prop) (U : I → X → A → ℂ) (hU : IsometryFamily U) :
    IsometryFamily (fun i : Subtype p => U i.val) := by
  refine ⟨fun i => hU.1 i.val, ?_⟩
  intro i j h
  exact hU.2 _ _ (fun hij => h (Subtype.ext hij))

theorem restricted_sum (p : I → Prop) [DecidablePred p] (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Subtype p, f i.val ≤ ∑ i, f i := by
  rw [← sum_subtype (univ.filter p) (by intro i; simp) f]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hf i)

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] in
theorem amplitude_sub (p : I → Prop) [DecidablePred p]
    (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (q : (X × Y) × ((A × B) × Bool)) :
    amplitude c U V q -
    amplitude (fun i : Subtype p => c i.val) (fun i => U i.val) (fun i => V i.val) q =
    amplitude (fun i : Subtype (fun j => ¬p j) => c i.val)
      (fun i => U i.val) (fun i => V i.val) q := by
  unfold amplitude psi
  rw [coord_sub]
  congr 1
  exact sub_eq_of_eq_add (by
    rw [add_comm]
    exact (Fintype.sum_subtype_add_sum_subtype p
      (fun i => (c i : ℂ) * U i q.1.1 q.2.1.1 * conj (V i q.1.2 q.2.1.2))).symm)

theorem spectral_loss (p : I → Prop) [DecidablePred p]
    (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (hU : IsometryFamily U) (hV : IsometryFamily V) :
    loss (amplitude c U V)
      (amplitude (fun i : Subtype p => c i.val) (fun i => U i.val) (fun i => V i.val)) =
    ∑ i : Subtype (fun j => ¬p j), c i.val ^ 2 := by
  unfold loss
  simp only [amplitude_sub p]
  exact amplitude_sum _ _ _ (isometry_restrict _ _ hU) (isometry_restrict _ _ hV)

theorem spectral_mass (p : I → Prop) [DecidablePred p]
    (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (hU : IsometryFamily U) (hV : IsometryFamily V) (hn : ∑ i, c i ^ 2 = 1) :
    ∑ t, amplitude (fun i : Subtype p => c i.val)
      (fun i => U i.val) (fun i => V i.val) t ^ 2 ≤ 1 := by
  rw [amplitude_sum _ _ _ (isometry_restrict _ _ hU) (isometry_restrict _ _ hV)]
  exact (restricted_sum p (fun i => c i ^ 2) (fun _ => sq_nonneg _)).trans hn.le

def restrictedCompression (p : I → Prop) [DecidablePred p]
    (c : I → ℝ) (U : I → X → A → ℂ) (V : I → Y → B → ℂ)
    (hU : IsometryFamily U) (hV : IsometryFamily V) {w : ℝ}
    (hu : ∀ x, ∑ y, distribution c U V x y = w)
    (hv : ∀ y, ∑ x, distribution c U V x y = w) :
    Compression
      (blocks (amplitude (fun i : Subtype p => c i.val) (fun i => U i.val) (fun i => V i.val)))
      (Subtype p) Bool w := by
  refine amplitudeCompression _ _ _ (isometry_restrict p U hU) (isometry_restrict p V hV) ?_ ?_
  · intro x
    have hh := hu x
    rw [distribution_row c U V hV] at hh
    exact (restricted_sum p (fun i => c i ^ 2 * energy (U i x))
      (fun i => mul_nonneg (sq_nonneg _) (energy_nonneg _))).trans hh.le
  · intro y
    have hh := hv y
    rw [distribution_column c U V hU] at hh
    exact (restricted_sum p (fun i => c i ^ 2 * energy (V i y))
      (fun i => mul_nonneg (sq_nonneg _) (energy_nonneg _))).trans hh.le
#print axioms coord_sq
#print axioms coord_sub
#print axioms coord_product
#print axioms normSq_sum
#print axioms energy_nonneg
#print axioms overlap_self
#print axioms overlap_bound
#print axioms amplitude_blocks
#print axioms term_overlap
#print axioms distribution_expand
#print axioms distribution_flip
#print axioms pair_row
#print axioms distribution_row
#print axioms distribution_column
#print axioms distribution_sum
#print axioms amplitude_sum
#print axioms amplitude_factor
#print axioms isometry_restrict
#print axioms restricted_sum
#print axioms amplitude_sub
#print axioms spectral_loss
#print axioms spectral_mass
end Amplitudes

section Schmidt
variable {K : ℕ} {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

/-- Every complex Schmidt amplitude with the prescribed block masses
has the entropy gap. The column families can have arbitrary finite
multiplicities. No assumption on their truncations is needed. -/
theorem schmidt_separation (s : ℕ) (hs : 0 < s) (hK : K = 3 * width s)
    (c : I → ℝ) (U : I → Word K → A → ℂ) (V : I → Word K → B → ℂ)
    (hU : IsometryFamily U) (hV : IsometryFamily V)
    (hP : distribution c U V = law (width s) (tilt s)) :
    0 ≤ information (distribution c U V) ∧
    information (distribution c U V) * Real.log 2 ≤ 3 / 2^(2*s) ∧
    2^(2*s) / 256 ≤ entropyBits (fun i => c i ^ 2) := by
  let p := fun i => (1 : ℝ) / 2^(depth s) < c i ^ 2
  have hm : 0 < width s := Nat.two_pow_pos _
  have hk : width s < K := by omega
  have hu : ∀ x, ∑ y, distribution c U V x y = 1 / 2^K := by
    rw [hP]
    exact law_row hk _
  have hv : ∀ y, ∑ x, distribution c U V x y = 1 / 2^K := by
    rw [hP]
    exact law_column hk _
  have hn : ∑ i, c i ^ 2 = 1 := by
    rw [← distribution_sum c U V hU hV, hP]
    exact law_normalized hk _
  have hc : Fintype.card (Subtype p) ≤ heavyCount (fun i => c i ^ 2) (depth s) := by
    rw [Fintype.card_subtype]
    exact le_rfl
  have ht : ∑ i : Subtype (fun j => ¬p j), c i.val ^ 2 =
      thinMass (fun i => c i ^ 2) (depth s) := by
    rw [← sum_subtype (univ.filter (fun j => ¬p j)) (by intro i; simp) (fun i => c i ^ 2)]
    simp only [sum_filter, p, not_lt, thinMass]
  have h := dyadic_separation s hs hK (amplitude c U V) _ (fun i => c i ^ 2)
    (fun _ => sq_nonneg _) hn ((amplitude_blocks _ _ _).trans hP)
    (spectral_mass p c U V hU hV hn) (restrictedCompression p c U V hU hV hu hv)
    hc ((spectral_loss p c U V hU hV).trans ht)
  rw [amplitude_blocks] at h
  exact h

#print axioms schmidt_separation
end Schmidt

section Positive
open Matrix
open scoped MatrixOrder ComplexOrder ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem psd_factor (A : Matrix I I ℂ) (ha : A.PosSemidef) :
    (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
  have hh : (CFC.sqrt A).IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  rw [hh.eq]
  exact CFC.sqrt_mul_sqrt_self A ha.nonneg

theorem unitary_trace (U : unitary (Matrix I I ℂ)) (A : Matrix I I ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

theorem unitary_psd (U : unitary (Matrix I I ℂ)) (A : Matrix I I ℂ) (ha : A.PosSemidef) :
    (Unitary.conjStarAlgAut ℂ _ U A).PosSemidef := by
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  exact ha.mul_mul_conjTranspose_same _

def rootColumn {X : Type*} (A : X → Matrix I I ℂ) (i : I) (x : X) (a : I) : ℂ :=
  CFC.sqrt (A x) a i

theorem root_overlap {X : Type*} (A : X → Matrix I I ℂ) (ha : ∀ x, (A x).PosSemidef)
    (i j : I) (x : X) :
    overlap (rootColumn A i x) (rootColumn A j x) = A x i j := by
  refine Eq.trans ?_ (congrArg (fun M => M i j) (psd_factor (A x) (ha x)))
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro a _
  rw [conjTranspose_apply]
  rfl

theorem root_energy {X : Type*} (A : X → Matrix I I ℂ) (ha : ∀ x, (A x).PosSemidef)
    (i : I) (x : X) :
    energy (rootColumn A i x) = (A x i i).re := by
  rw [← root_overlap A ha i i x, overlap_self, Complex.ofReal_re]

#print axioms psd_factor
#print axioms unitary_trace
#print axioms unitary_psd
#print axioms root_overlap
#print axioms root_energy

theorem root_aggregate {X : Type*} [Fintype X] (A : X → Matrix I I ℂ)
    (ha : ∀ x, (A x).PosSemidef) (v : I → ℝ)
    (hs : ∑ x, A x = Matrix.diagonal (fun i => (v i : ℂ))) (i j : I) :
    ∑ x, overlap (rootColumn A i x) (rootColumn A j x) =
      if i = j then (v i : ℂ) else 0 := by
  simp only [root_overlap A ha]
  rw [← Matrix.sum_apply, hs, Matrix.diagonal_apply]

theorem root_total {X : Type*} [Fintype X] (A : X → Matrix I I ℂ)
    (ha : ∀ x, (A x).PosSemidef) (v : I → ℝ)
    (hs : ∑ x, A x = Matrix.diagonal (fun i => (v i : ℂ))) (i : I) :
    ∑ x, energy (rootColumn A i x) = v i := by
  simp only [root_energy A ha]
  rw [← Complex.re_sum, ← Matrix.sum_apply, hs, Matrix.diagonal_apply_eq, Complex.ofReal_re]

def normalizedColumn {X : Type*} (A : X → Matrix I I ℂ) (v : I → ℝ)
    (i : {j // 0 < v j}) (x : X) (a : I) : ℂ :=
  rootColumn A i.val x a / (Real.sqrt (v i.val) : ℂ)

theorem normalized_energy {X : Type*} (A : X → Matrix I I ℂ) (v : I → ℝ)
    (i : {j // 0 < v j}) (x : X) :
    energy (normalizedColumn A v i x) = energy (rootColumn A i.val x) / v i.val := by
  simp only [energy, normalizedColumn, Complex.normSq_div, Complex.normSq_ofReal,
    Real.mul_self_sqrt i.property.le, sum_div]

theorem normalized_overlap {X : Type*} (A : X → Matrix I I ℂ) (v : I → ℝ)
    (i j : {k // 0 < v k}) (x : X) :
    overlap (normalizedColumn A v i x) (normalizedColumn A v j x) =
      overlap (rootColumn A i.val x) (rootColumn A j.val x) /
      ((Real.sqrt (v i.val) : ℂ) * (Real.sqrt (v j.val) : ℂ)) := by
  unfold overlap normalizedColumn
  simp only [map_div₀, Complex.conj_ofReal, div_mul_div_comm, sum_div]

theorem normalized_isometry {X : Type*} [Fintype X] (A : X → Matrix I I ℂ)
    (ha : ∀ x, (A x).PosSemidef) (v : I → ℝ)
    (hs : ∑ x, A x = Matrix.diagonal (fun i => (v i : ℂ))) :
    IsometryFamily (normalizedColumn A v) := by
  constructor
  · intro i
    simp only [normalized_energy, ← sum_div, root_total A ha v hs, div_self i.property.ne']
  · intro i j h
    have hij : i.val ≠ j.val := fun he => h (Subtype.ext he)
    simp only [normalized_overlap, ← sum_div, root_aggregate A ha v hs,
      ite_eq_right hij, zero_div]

theorem effects_isometry {Y : Type*} [Fintype Y] (B : Y → Matrix I I ℂ)
    (hb : ∀ y, (B y).PosSemidef) (v : I → ℝ) (hs : ∑ y, B y = 1) :
    IsometryFamily (fun i : {j // 0 < v j} => rootColumn B i.val) := by
  have hh : ∑ y, B y = Matrix.diagonal (fun _ => ((1:ℝ) : ℂ)) := by
    simp only [Complex.ofReal_one, diagonal_one, hs]
  constructor
  · intro i
    exact root_total B hb (fun _ => 1) hh i.val
  · intro i j h
    have hij : i.val ≠ j.val := fun he => h (Subtype.ext he)
    rw [root_aggregate B hb (fun _ => 1) hh, ite_eq_right hij]

theorem zero_column {X : Type*} [Fintype X] (A : X → Matrix I I ℂ)
    (ha : ∀ x, (A x).PosSemidef) (v : I → ℝ)
    (hs : ∑ x, A x = Matrix.diagonal (fun i => (v i : ℂ)))
    {i : I} (hz : v i = 0) (x : X) (a : I) : rootColumn A i x a = 0 := by
  have h := (root_total A ha v hs i).trans hz
  have hh := (sum_eq_zero_iff_of_nonneg (fun _ _ => energy_nonneg _)).mp h x (mem_univ _)
  have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hh a (mem_univ _)
  exact Complex.normSq_eq_zero.mp he

theorem psi_root {X Y : Type*} [Fintype X]
    (A : X → Matrix I I ℂ) (B : Y → Matrix I I ℂ)
    (ha : ∀ x, (A x).PosSemidef) (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ x, A x = Matrix.diagonal (fun i => (v i : ℂ)))
    (x : X) (y : Y) (ab : I × I) :
    psi (fun i : {j // 0 < v j} => Real.sqrt (v i.val)) (normalizedColumn A v)
      (fun i => rootColumn B i.val) x y ab =
      (CFC.sqrt (A x) * (CFC.sqrt (B y))ᴴ) ab.1 ab.2 := by
  let f := fun i => rootColumn A i x ab.1 * conj (rootColumn B i y ab.2)
  calc
    _ = ∑ i : {j // 0 < v j}, f i.val := by
      unfold psi
      apply sum_congr rfl
      intro i _
      have hn : (Real.sqrt (v i.val) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr i.property).ne'
      rw [normalizedColumn, mul_div_cancel₀ _ hn]
    _ = ∑ i, f i := by
      rw [← sum_subtype (univ.filter (fun i => 0 < v i)) (by intro i; simp) f]
      apply sum_subset (filter_subset _ _)
      intro i hi h
      have hz : v i = 0 := le_antisymm
        (le_of_not_gt (fun hp => h (mem_filter.mpr ⟨hi,hp⟩))) (hv i)
      dsimp [f]
      rw [zero_column A ha v hs hz, zero_mul]
    _ = _ := by
      rw [Matrix.mul_apply]
      apply sum_congr rfl
      intro i _
      rw [Matrix.conjTranspose_apply]
      rfl

omit [DecidableEq I] in
theorem matrix_energy (M : Matrix I I ℂ) :
    energy (fun ab : I × I => M ab.1 ab.2) = (M * Mᴴ).trace.re := by
  unfold energy Matrix.trace
  rw [Fintype.sum_prod_type, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_apply, ← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re]

theorem root_trace (A B : Matrix I I ℂ) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ((CFC.sqrt A * (CFC.sqrt B)ᴴ) * (CFC.sqrt A * (CFC.sqrt B)ᴴ)ᴴ).trace =
      (A * B).trace := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    Matrix.mul_assoc (CFC.sqrt A), psd_factor B hb, trace_mul_cycle, psd_factor A ha]

theorem root_distribution {X Y : Type*} [Fintype X]
    (A : X → Matrix I I ℂ) (B : Y → Matrix I I ℂ)
    (ha : ∀ x, (A x).PosSemidef) (hb : ∀ y, (B y).PosSemidef)
    (v : I → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ x, A x = Matrix.diagonal (fun i => (v i : ℂ))) :
    distribution (fun i : {j // 0 < v j} => Real.sqrt (v i.val)) (normalizedColumn A v)
      (fun i => rootColumn B i.val) = fun x y => (A x * B y).trace.re := by
  funext x y
  have he := funext (psi_root A B ha v hv hs x y)
  unfold distribution
  rw [he, matrix_energy, root_trace _ _ (ha x) (hb y)]


omit [DecidableEq I] in
theorem support_entropy (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) :
    entropyBits (fun i : {j // 0 < v j} => Real.sqrt (v i.val) ^ 2) = entropyBits v := by
  let f := fun i => v i * (-Real.logb 2 (v i))
  refine Eq.trans (b := ∑ i : {j // 0 < v j}, f i.val) ?_ ?_
  · unfold entropyBits
    apply sum_congr rfl
    intro i _
    simp only [Real.sq_sqrt i.property.le, f]
  · rw [← sum_subtype (univ.filter (fun i => 0 < v i)) (by intro i; simp) f]
    apply sum_subset (filter_subset _ _)
    intro i hi h
    have hz : v i = 0 := le_antisymm
      (le_of_not_gt (fun hp => h (mem_filter.mpr ⟨hi,hp⟩))) (hv i)
    dsimp [f]
    rw [hz, zero_mul]
#print axioms root_aggregate
#print axioms root_total
#print axioms normalized_energy
#print axioms normalized_overlap
#print axioms normalized_isometry
#print axioms effects_isometry
#print axioms zero_column
#print axioms psi_root
#print axioms matrix_energy
#print axioms root_trace
#print axioms root_distribution
#print axioms support_entropy
end Positive

section MeasuredEnsemble
open Matrix
open scoped MatrixOrder ComplexOrder
variable {K : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- Every finite-dimensional complex state ensemble and POVM with the
exact joint law. A singular stationary density is permitted. -/
theorem ensemble_separation (s : ℕ) (hs : 0 < s) (hK : K = 3 * width s)
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef)
    (A B : Word K → Matrix I I ℂ)
    (ha : ∀ x, (A x).PosSemidef) (hb : ∀ y, (B y).PosSemidef)
    (hA : ∑ x, A x = ρ) (hB : ∑ y, B y = 1)
    (hP : ∀ x y, (A x * B y).trace.re = law (width s) (tilt s) x y) :
    0 ≤ information (law (K:=K) (width s) (tilt s)) ∧
    information (law (K:=K) (width s) (tilt s)) * Real.log 2 ≤ 3 / 2^(2*s) ∧
    2^(2*s) / 256 ≤ entropyBits hρ.1.eigenvalues := by
  let v := hρ.1.eigenvalues
  let E := star hρ.1.eigenvectorUnitary
  let rotate := Unitary.conjStarAlgAut ℂ _ E
  let A' := fun x => rotate (A x)
  let B' := fun y => rotate (B y)
  have hv : ∀ i, 0 ≤ v i := hρ.eigenvalues_nonneg
  have ha' : ∀ x, (A' x).PosSemidef := fun x => unitary_psd E _ (ha x)
  have hb' : ∀ y, (B' y).PosSemidef := fun y => unitary_psd E _ (hb y)
  have hA' : ∑ x, A' x = Matrix.diagonal (fun i => (v i : ℂ)) := by
    unfold A'
    rw [← map_sum, hA]
    exact hρ.1.conjStarAlgAut_star_eigenvectorUnitary
  have hB' : ∑ y, B' y = 1 := by
    unfold B'
    rw [← map_sum, hB, map_one]
  have hP' : (fun x y => (A' x * B' y).trace.re) = law (width s) (tilt s) := by
    funext x y
    unfold A' B'
    rw [← map_mul]
    exact (congrArg Complex.re (unitary_trace E (A x * B y))).trans (hP x y)
  have he := (root_distribution A' B' ha' hb' v hv hA').trans hP'
  have h := schmidt_separation s hs hK _ _ _
    (normalized_isometry A' ha' v hA') (effects_isometry B' hb' v hB') he
  rw [he, support_entropy v hv] at h
  exact h

#print axioms ensemble_separation
end MeasuredEnsemble

section Maps
open scoped MatrixOrder ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev MatMap (I : Type*) := Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ

def prepend {n : ℕ} (a : Bool) (x : Word n) : Word (n+1) :=
  Fin.cons a x

theorem word_sum_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Word (n+1) → M) :
    ∑ w, f w = ∑ a : Bool, ∑ x : Word n, f (prepend a x) := by
  let e : Bool × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ => Bool)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

def forward (F : Bool → MatMap I) : (n : ℕ) → Word n → MatMap I
  | 0, _ => LinearMap.id
  | n+1, w => (forward F n (fun i => w i.succ)).comp (F (w 0))

def backward (G : Bool → MatMap I) : (n : ℕ) → Word n → MatMap I
  | 0, _ => LinearMap.id
  | n+1, w => (G (w 0)).comp (backward G n (fun i => w i.succ))

omit [Fintype I] [DecidableEq I] in
theorem forward_step (F : Bool → MatMap I) (n : ℕ) (a : Bool) (x : Word n)
    (ρ : Matrix I I ℂ) :
    forward F (n+1) (prepend a x) ρ = forward F n x (F a ρ) := by
  simp [forward, prepend]

omit [Fintype I] [DecidableEq I] in
theorem backward_step (G : Bool → MatMap I) (n : ℕ) (a : Bool) (x : Word n)
    (Z : Matrix I I ℂ) :
    backward G (n+1) (prepend a x) Z = G a (backward G n x Z) := by
  simp [backward, prepend]

omit [Fintype I] [DecidableEq I] in
theorem forward_sum (F : Bool → MatMap I) (ρ : Matrix I I ℂ)
    (hs : ∑ a, F a ρ = ρ) (K : ℕ) :
    ∑ w, forward F K w ρ = ρ := by
  induction K with
  | zero => simp [forward]
  | succ n ih =>
    rw [word_sum_succ, sum_comm]
    simp only [forward_step, ← map_sum, hs, ih]

omit [Fintype I] in
theorem backward_sum (G : Bool → MatMap I)
    (hu : ∑ a, G a 1 = 1) (K : ℕ) :
    ∑ w, backward G K w 1 = 1 := by
  induction K with
  | zero => simp [backward]
  | succ n ih =>
    rw [word_sum_succ]
    simp only [backward_step, ← map_sum, ih, hu]

omit [Fintype I] [DecidableEq I] in
theorem forward_positive (F : Bool → MatMap I)
    (hf : ∀ a (X : Matrix I I ℂ), X.PosSemidef → (F a X).PosSemidef)
    (n : ℕ) (w : Word n) (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) :
    (forward F n w ρ).PosSemidef := by
  induction n generalizing ρ with
  | zero => exact hρ
  | succ n ih => exact ih _ _ (hf _ ρ hρ)

omit [Fintype I] [DecidableEq I] in
theorem backward_positive (G : Bool → MatMap I)
    (hg : ∀ a (X : Matrix I I ℂ), X.PosSemidef → (G a X).PosSemidef)
    (n : ℕ) (w : Word n) (Z : Matrix I I ℂ) (hZ : Z.PosSemidef) :
    (backward G n w Z).PosSemidef := by
  induction n with
  | zero => exact hZ
  | succ n ih => exact hg _ _ (ih _)

omit [DecidableEq I] in
theorem word_dual (F G : Bool → MatMap I)
    (hd : ∀ a X Z, (F a X * Z).trace = (X * G a Z).trace)
    (n : ℕ) (w : Word n) (X Z : Matrix I I ℂ) :
    (forward F n w X * Z).trace = (X * backward G n w Z).trace := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [forward, backward, LinearMap.comp_apply, LinearMap.comp_apply, ih, hd]

/-- Arbitrary positive operation maps with positive trace-duals. The
word probabilities need agree only for one pair of adjacent K-blocks. -/
theorem stationary_maps_separation {K : ℕ} (s : ℕ) (hs : 0 < s) (hK : K = 3 * width s)
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef)
    (F G : Bool → MatMap I)
    (hf : ∀ a (X : Matrix I I ℂ), X.PosSemidef → (F a X).PosSemidef)
    (hg : ∀ a (X : Matrix I I ℂ), X.PosSemidef → (G a X).PosSemidef)
    (hd : ∀ a X Z, (F a X * Z).trace = (X * G a Z).trace)
    (hsum : ∑ a, F a ρ = ρ) (hunital : ∑ a, G a 1 = 1)
    (hP : ∀ x y, (forward F K y (forward F K x ρ)).trace.re =
      law (width s) (tilt s) x y) :
    0 ≤ information (law (K:=K) (width s) (tilt s)) ∧
    information (law (K:=K) (width s) (tilt s)) * Real.log 2 ≤ 3 / 2^(2*s) ∧
    2^(2*s) / 256 ≤ entropyBits hρ.1.eigenvalues := by
  refine ensemble_separation s hs hK ρ hρ
    (fun x => forward F K x ρ) (fun y => backward G K y 1)
    (fun x => forward_positive F hf K x ρ hρ)
    (fun y => backward_positive G hg K y 1 Matrix.PosSemidef.one)
    (forward_sum F ρ hsum K) (backward_sum G hunital K) ?_
  intro x y
  rw [← word_dual F G hd, Matrix.mul_one, hP]
#print axioms word_sum_succ
#print axioms forward_step
#print axioms backward_step
#print axioms forward_sum
#print axioms backward_sum
#print axioms forward_positive
#print axioms backward_positive
#print axioms word_dual
#print axioms stationary_maps_separation
end Maps


section Kraus
open Matrix
open scoped MatrixOrder ComplexOrder
variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R]

def operation (M : R → Matrix I I ℂ) : MatMap I where
  toFun X := ∑ r, M r * X * (M r)ᴴ
  map_add' X Z := by simp only [Matrix.mul_add, Matrix.add_mul, sum_add_distrib]
  map_smul' z X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sum]

omit [DecidableEq I] in
theorem operation_apply (M : R → Matrix I I ℂ) (X : Matrix I I ℂ) :
    operation M X = ∑ r, M r * X * (M r)ᴴ := rfl

omit [DecidableEq I] in
theorem operation_positive (M : R → Matrix I I ℂ) (X : Matrix I I ℂ)
    (hx : X.PosSemidef) : (operation M X).PosSemidef := by
  rw [operation_apply, ← Matrix.nonneg_iff_posSemidef]
  exact sum_nonneg fun r _ => (hx.mul_mul_conjTranspose_same _).nonneg

omit [DecidableEq I] in
theorem operation_dual (M : R → Matrix I I ℂ) (X Z : Matrix I I ℂ) :
    (operation M X * Z).trace =
      (X * operation (fun r => (M r)ᴴ) Z).trace := by
  rw [operation_apply, operation_apply, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_sum, Matrix.trace_sum]
  apply sum_congr rfl
  intro r _
  rw [conjTranspose_conjTranspose, Matrix.mul_assoc (M r) X,
    Matrix.mul_assoc (M r) _ Z, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem stationary_kraus_separation {K : ℕ} (s : ℕ) (hs : 0 < s) (hK : K = 3 * width s)
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (M : Bool → R → Matrix I I ℂ)
    (hstat : ∑ a, ∑ r, M a r * ρ * (M a r)ᴴ = ρ)
    (htp : ∑ a, ∑ r, (M a r)ᴴ * M a r = 1)
    (hP : ∀ x y, (forward (fun a => operation (M a)) K y
      (forward (fun a => operation (M a)) K x ρ)).trace.re =
      law (width s) (tilt s) x y) :
    0 ≤ information (law (K:=K) (width s) (tilt s)) ∧
    information (law (K:=K) (width s) (tilt s)) * Real.log 2 ≤ 3 / 2^(2*s) ∧
    2^(2*s) / 256 ≤ entropyBits hρ.1.eigenvalues := by
  refine stationary_maps_separation s hs hK ρ hρ
    (fun a => operation (M a)) (fun a => operation (fun r => (M a r)ᴴ))
    (fun _ => operation_positive _) (fun _ => operation_positive _)
    (fun a => operation_dual (M a)) hstat ?_ hP
  simp only [operation_apply, Matrix.mul_one, Matrix.conjTranspose_conjTranspose, htp]

#print axioms operation_apply
#print axioms operation_positive
#print axioms operation_dual
#print axioms stationary_kraus_separation
end Kraus

section Registers
variable {K m : ℕ}

def shift (x : Word K) (a : Bool) (i : Fin K) : Bool :=
  if i.val+1 < K then bit x (i.val+1) else a

def predecessor (z : Word K) (u : Bool) (i : Fin K) : Bool :=
  if i.val = 0 then u else bit z (i.val-1)

def registerAt (x y : Word K) (t : ℕ) (i : Fin K) : Bool :=
  joinBit x y (t+i.val)

theorem register_zero (x y : Word K) : registerAt x y 0 = x := by
  funext i
  simp [registerAt, joinBit, bit]

theorem register_terminal (x y : Word K) : registerAt x y K = y := by
  funext i
  have hn : ¬K+i.val < K := by omega
  simp [registerAt, joinBit, hn, bit]

theorem register_step (x y : Word K) (j : Fin K) :
    shift (registerAt x y j.val) (y j) = registerAt x y (j.val+1) := by
  funext i
  by_cases h : i.val+1 < K
  · simp only [shift,h,↓reduceIte,bit,↓reduceDIte,registerAt]
    rw [show j.val + (i.val+1) = j.val+1+i.val by omega]
  · have hh : ¬ j.val+1+i.val < K := by omega
    simp only [shift,h,↓reduceIte,registerAt,joinBit,hh]
    rw [show j.val+1+i.val-K = j.val by omega]
    simp [bit]

theorem reconstruct_shift (hK : 0 < K) (z : Word K) (u : Bool) :
    shift (predecessor z u) (bit z (K-1)) = z := by
  funext i
  by_cases h : i.val+1 < K
  · simp [shift, h, bit, predecessor]
  · rw [shift, ite_eq_right h, show K-1=i.val by omega]
    simp [bit]

def previousPair (p : Word K × Bool) : Word K × Bool :=
  (predecessor p.1 p.2, bit p.1 (K-1))

theorem previous_bijective (hK : 0 < K) :
    Function.Bijective (previousPair (K:=K)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  have hi : Function.LeftInverse
      (fun p : Word K × Bool => (shift p.1 p.2, bit p.1 0)) previousPair := by
    rintro ⟨z,u⟩
    simp only [previousPair,reconstruct_shift hK]
    simp [bit,hK,predecessor]
  exact hi.injective


def feedback (m : ℕ) (x : Word K) : ℝ :=
  ∏ i : Fin m, if bit x (K-(i.val+1)) then signBit (bit x (i.val+1)) else 1

def nextWeight (m : ℕ) (bias : ℝ) (x : Word K) (a : Bool) : ℝ :=
  (1 + bias * (signBit (bit x 0) * signBit a * feedback m x)) / 2

theorem feedback_sq (x : Word K) : feedback m x ^ 2 = 1 := by
  unfold feedback
  rw [← prod_pow]
  apply prod_eq_one
  intro i _
  split <;> simp [signBit_sq]

theorem nextWeight_pos {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (x : Word K) (a : Bool) : 0 < nextWeight m bias x a := by
  have he : (signBit (bit x 0) * signBit a * feedback m x)^2 = 1 := by
    rw [mul_pow,mul_pow,signBit_sq,signBit_sq,feedback_sq,one_mul,one_mul]
  unfold nextWeight
  rcases sq_eq_one_iff.mp he with h|h <;> rw [h] <;> linarith

theorem outgoing (bias : ℝ) (x : Word K) : ∑ a, nextWeight m bias x a = 1 := by
  rw [Fintype.sum_bool]
  simp [nextWeight, signBit]
  ring

theorem feedback_predecessor (hK : m < K) (z : Word K) (u v : Bool) :
    feedback m (predecessor z u) = feedback m (predecessor z v) := by
  have h : ∀ n : ℕ, 0 < n → bit (predecessor z u) n = bit (predecessor z v) n := by
    intro n hn
    by_cases hlt : n < K
    · simp [bit,hlt,predecessor,hn.ne']
    · simp [bit,hlt]
  apply prod_congr rfl
  intro i _
  rw [h _ (by omega), h _ (by omega)]

theorem incoming (hK : m < K) (bias : ℝ) (z : Word K) (a : Bool) :
    ∑ u, nextWeight m bias (predecessor z u) a = 1 := by
  have h0 : 0 < K := by omega
  have hp : ∀ u, bit (predecessor z u) 0 = u := by
    intro u
    simp [bit,h0,predecessor]
  rw [Fintype.sum_bool]
  simp only [nextWeight, hp, feedback_predecessor hK z true false]
  change (1 + bias * (-1 * signBit a * feedback m (predecessor z false))) / 2 +
    (1 + bias * (1 * signBit a * feedback m (predecessor z false))) / 2 = 1
  ring


/-- Invariance of the uniform law, tested against an arbitrary function.
Both sides are unnormalized sums, with the same factor 2^K suppressed. -/
theorem invariant_register (hK : m < K) (bias : ℝ) (f : Word K → ℝ) :
    ∑ x, ∑ a, nextWeight m bias x a * f (shift x a) = ∑ z, f z := by
  let g := fun p : Word K × Bool => nextWeight m bias p.1 p.2 * f (shift p.1 p.2)
  have he : ∑ p, g (previousPair p) = ∑ p, g p :=
    Fintype.sum_bijective _ (previous_bijective (by omega : 0 < K)) _ _ (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type g] at he
  refine Eq.trans he.symm ?_
  apply sum_congr rfl
  intro z _
  simp only [g, previousPair, reconstruct_shift (by omega : 0<K), ← sum_mul,
    incoming hK, one_mul]

theorem feedback_register (hK : m < K) (x y : Word K) (t : Fin K) :
    feedback m (registerAt x y t.val) = interaction m x y t := by
  unfold feedback interaction
  apply prod_congr rfl
  intro i _
  have h1 : K-(i.val+1)<K := by omega
  have h2 : i.val+1<K := by omega
  simp only [bit, h1, h2, ↓reduceDIte, registerAt]
  rw [show t.val + (K-(i.val+1)) = K+t.val-(i.val+1) by omega,
    show t.val+(i.val+1)=t.val+i.val+1 by omega]

theorem path_entry (hK : m < K) (bias : ℝ) (x y : Word K) (t : Fin K) :
    nextWeight m bias (registerAt x y t.val) (y t) =
      weight bias (innovations m x y t) := by
  have h0 : 0 < K := by omega
  have hh : bit (registerAt x y t.val) 0 = x t := by
    simp [bit,h0,registerAt,joinBit]
  rw [nextWeight,hh,feedback_register hK,weight,sign_innovations]
  rfl

theorem path_law (hK : m < K) (bias : ℝ) (x y : Word K) :
    (1 / (2 : ℝ)^K) *
      (∏ t : Fin K, nextWeight m bias (registerAt x y t.val) (y t)) =
      law m bias x y := by
  simp only [law, productLaw, path_entry hK]

/-- Distinct histories have a common suffix extension after which the
next-symbol probabilities differ. Positivity makes the extension admissible. -/
theorem predictive_distinction (hK : m < K) {bias : ℝ} (hb : 0 < bias)
    {x z : Word K} (hne : x ≠ z) :
    ∃ j : Fin K, ∀ y : Word K,
      nextWeight m bias (registerAt x y j.val) (y j) ≠
      nextWeight m bias (registerAt z y j.val) (y j) := by
  let S := univ.filter (fun t => x t ≠ z t)
  have hn : S.Nonempty := by
    by_contra h
    apply hne
    funext j
    by_contra h'
    exact h ⟨j, mem_filter.mpr ⟨mem_univ _,h'⟩⟩
  let j := S.max' hn
  have hd : x j ≠ z j := (mem_filter.mp (S.max'_mem hn)).2
  have hh : ∀ t : Fin K, j.val < t.val → x t = z t := by
    intro t ht
    by_contra h
    have hg : t ≤ j := le_max' S t (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (not_le_of_gt ht) hg
  refine ⟨j, ?_⟩
  intro y he
  rw [path_entry hK, path_entry hK, weight, weight, sign_innovations,
    sign_innovations] at he
  have h : bias * stepSign m x y j = bias * stepSign m z y j := by linarith only [he]
  have h' := mul_left_cancel₀ hb.ne' h
  unfold stepSign at h'
  rw [interaction_suffix hK x z y j hh] at h'
  have hu := mul_right_cancel₀ (sq_one_ne_zero (interaction_sq z y j)) h'
  exact hd (signBit_inj (mul_right_cancel₀ (sq_one_ne_zero (signBit_sq _)) hu))

#print axioms register_zero
#print axioms register_terminal
#print axioms register_step
#print axioms reconstruct_shift
#print axioms previous_bijective
#print axioms feedback_sq
#print axioms nextWeight_pos
#print axioms outgoing
#print axioms feedback_predecessor
#print axioms incoming
#print axioms invariant_register
#print axioms feedback_register
#print axioms path_entry
#print axioms path_law
#print axioms predictive_distinction
end Registers

section Realization
open Matrix
open scoped MatrixOrder ComplexOrder
variable {K m : ℕ}

def pureRegister (x : Word K) (q : ℝ) : Matrix (Word K) (Word K) ℂ :=
  Matrix.single x x (q : ℂ)

def uniformRegister (K : ℕ) : Matrix (Word K) (Word K) ℂ :=
  Matrix.diagonal (fun _ => ((1 / (2 : ℝ)^K : ℝ) : ℂ))

def registerKraus (m : ℕ) (bias : ℝ) (a : Bool) (x : Word K) :
    Matrix (Word K) (Word K) ℂ :=
  Matrix.single (shift x a) x (Real.sqrt (nextWeight m bias x a) : ℂ)

def registerMap (m : ℕ) (bias : ℝ) (a : Bool) : MatMap (Word K) :=
  operation (registerKraus m bias a)

theorem uniform_decomposition (K : ℕ) :
    uniformRegister K = ∑ x : Word K, pureRegister x (1 / 2^K) := by
  unfold uniformRegister pureRegister
  rw [Matrix.sum_single_eq_diagonal]

theorem uniform_positive (K : ℕ) : (uniformRegister K).PosSemidef := by
  rw [uniformRegister, Matrix.posSemidef_diagonal_iff]
  intro _
  rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by positivity, rfl⟩

theorem uniform_trace (K : ℕ) : (uniformRegister K).trace = 1 := by
  rw [uniformRegister, Matrix.trace_diagonal, ← Complex.ofReal_sum]
  have h : ∑ _x : Word K, (1 : ℝ) / 2^K = 1 := by
    simpa only [mul_one] using uniform_sum K 1
  rw [h, Complex.ofReal_one]

theorem pure_sum {J : Type*} [Fintype J] (x : Word K) (f : J → ℝ) :
    ∑ i, pureRegister x (f i) = pureRegister x (∑ i, f i) := by
  ext i j : 1
  rw [Matrix.sum_apply]
  by_cases h : x = i ∧ x = j
  · obtain ⟨rfl,rfl⟩ := h
    simp only [pureRegister, single_apply_same, Complex.ofReal_sum]
  · simp only [pureRegister, single_apply, ite_eq_right h, sum_const_zero]

theorem registerMap_pure {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (a : Bool) (x : Word K) (q : ℝ) :
    registerMap m bias a (pureRegister x q) =
      pureRegister (shift x a) (q * nextWeight m bias x a) := by
  rw [registerMap, operation_apply, sum_eq_single x]
  · simp only [registerKraus, pureRegister, conjTranspose_single, Complex.star_def,
      Complex.conj_ofReal, single_mul_single_same]
    have h := Real.mul_self_sqrt (nextWeight_pos (m:=m) hb hu x a).le
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm _ q, mul_assoc, h]
  · intro z _ hne
    unfold registerKraus pureRegister
    rw [single_mul_single_of_ne _ _ _ _ hne, Matrix.zero_mul]
  · intro hn
    exact (hn (mem_univ _)).elim

theorem register_complete {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1) :
    ∑ a, ∑ x : Word K, (registerKraus m bias a x)ᴴ * registerKraus m bias a x = 1 := by
  rw [sum_comm]
  refine Eq.trans ?_ Matrix.sum_single_one
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ a, pureRegister x (nextWeight m bias x a) := by
      apply sum_congr rfl
      intro a _
      simp only [registerKraus, pureRegister, conjTranspose_single, Complex.star_def,
        Complex.conj_ofReal, single_mul_single_same]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (nextWeight_pos hb hu x a).le]
    _ = _ := by rw [pure_sum, outgoing, pureRegister, Complex.ofReal_one]

theorem register_stationary (hK : m < K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1) :
    ∑ a, registerMap m bias a (uniformRegister K) = uniformRegister K := by
  let q := (1:ℝ) / 2^K
  let f := fun p : Word K × Bool =>
    pureRegister (shift p.1 p.2) (q * nextWeight m bias p.1 p.2)
  have he : ∑ p, f (previousPair p) = ∑ p, f p :=
    Fintype.sum_bijective _ (previous_bijective (by omega : 0 < K)) _ _ (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type f] at he
  rw [uniform_decomposition]
  simp only [map_sum, registerMap_pure hb hu]
  rw [sum_comm]
  refine Eq.trans he.symm ?_
  apply sum_congr rfl
  intro z _
  simp only [f, previousPair, reconstruct_shift (by omega : 0<K), pure_sum,
    ← Finset.mul_sum, incoming hK, mul_one, q]

def segment (y : Word K) (j n : ℕ) (i : Fin n) : Bool := bit y (j+i.val)

def pathWeight (m : ℕ) (bias : ℝ) (x y : Word K) (j n : ℕ) : ℝ :=
  ∏ i : Fin n, nextWeight m bias (registerAt x y (j+i.val)) (bit y (j+i.val))

theorem segment_cons (y : Word K) (j n : ℕ) :
    segment y j (n+1) = prepend (bit y j) (segment y (j+1) n) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [segment, prepend]
  | succ i =>
    simp [segment, prepend]
    rw [show j+(i.val+1)=j+1+i.val by omega]

theorem pathWeight_succ (bias : ℝ) (x y : Word K) (j n : ℕ) :
    pathWeight m bias x y j (n+1) =
      nextWeight m bias (registerAt x y j) (bit y j) * pathWeight m bias x y (j+1) n := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, add_zero, Fin.val_succ]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [show j+(i.val+1)=j+1+i.val by omega]

theorem path_run {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (x y : Word K) (j n : ℕ) (hn : j+n ≤ K) (q : ℝ) :
    forward (registerMap m bias) n (segment y j n) (pureRegister (registerAt x y j) q) =
      pureRegister (registerAt x y (j+n)) (q * pathWeight m bias x y j n) := by
  induction n generalizing j q with
  | zero => simp [forward,pathWeight]
  | succ n ih =>
    have hj : j < K := by omega
    have hh : shift (registerAt x y j) (bit y j) = registerAt x y (j+1) := by
      simpa only [bit, hj, ↓reduceDIte] using register_step x y (⟨j,hj⟩ : Fin K)
    rw [segment_cons, forward_step, registerMap_pure hb hu, hh, ih (j+1) (by omega),
      pathWeight_succ, mul_assoc, show j+(n+1)=j+1+n by omega]

theorem block_run (hK : m < K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (x y : Word K) :
    forward (registerMap m bias) K y (pureRegister x (1/2^K)) =
      pureRegister y (law m bias x y) := by
  have hw : segment y 0 K = y := by funext i; simp [segment,bit]
  have h := path_run (m:=m) hb hu x y 0 K (by omega) (1/2^K)
  rw [hw, register_zero, zero_add, register_terminal] at h
  refine Eq.trans h ?_
  unfold pathWeight
  simp only [zero_add, bit, Fin.isLt, ↓reduceDIte, Fin.eta]
  rw [path_law hK]

theorem stationary_block (hK : m < K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (x : Word K) :
    forward (registerMap m bias) K x (uniformRegister K) =
      pureRegister x (1/2^K) := by
  rw [uniform_decomposition,map_sum]
  simp only [block_run hK hb hu, pure_sum, law_column hK]

theorem stationary_joint (hK : m < K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (x y : Word K) :
    (forward (registerMap m bias) K y
      (forward (registerMap m bias) K x (uniformRegister K))).trace.re =
      law m bias x y := by
  rw [stationary_block hK hb hu, block_run hK hb hu, pureRegister,
    Matrix.trace_single_eq_same, Complex.ofReal_re]
#print axioms uniform_decomposition
#print axioms uniform_positive
#print axioms uniform_trace
#print axioms pure_sum
#print axioms registerMap_pure
#print axioms register_complete
#print axioms register_stationary
#print axioms segment_cons
#print axioms pathWeight_succ
#print axioms path_run
#print axioms block_run
#print axioms stationary_block
#print axioms stationary_joint
end Realization

section BlockEntropy
open scoped MatrixOrder ComplexOrder
variable {K m : ℕ} {I : Type*} [Fintype I]

def termBits (p : ℝ) : ℝ := p * (-Real.logb 2 p)

def blockBits (F : Bool → MatMap I) (ρ : Matrix I I ℂ) (n : ℕ) : ℝ :=
  ∑ w, termBits (forward F n w ρ).trace.re

def binaryBits (bias : ℝ) : ℝ :=
  termBits ((1+bias)/2) + termBits ((1-bias)/2)

theorem termBits_mul (p q : ℝ) :
    termBits (p*q) = termBits p * q + p * termBits q := by
  by_cases hp : p = 0
  · simp [hp, termBits]
  by_cases hq : q = 0
  · simp [hq, termBits]
  rw [termBits, Real.logb_mul hp hq]
  unfold termBits
  ring

theorem nextBits (bias : ℝ) (x : Word K) :
    ∑ a, termBits (nextWeight m bias x a) = binaryBits bias := by
  have he : (signBit (bit x 0) * feedback m x) ^ 2 = 1 := by
    rw [mul_pow, signBit_sq, feedback_sq, one_mul]
  rw [Fintype.sum_bool]
  have lt : nextWeight m bias x true = (1-bias*(signBit (bit x 0)*feedback m x))/2 := by
    rw [nextWeight, show signBit true = -1 by rfl]
    ring
  have lf : nextWeight m bias x false = (1+bias*(signBit (bit x 0)*feedback m x))/2 := by
    rw [nextWeight, show signBit false = 1 by rfl, mul_one]
  rw [lt,lf]
  rcases sq_eq_one_iff.mp he with h|h
  · rw [h,mul_one,add_comm]
    rfl
  · rw [h,mul_neg_one,sub_neg_eq_add,← sub_eq_add_neg]
    rfl

theorem blockBits_succ (F : Bool → MatMap I) (ρ : Matrix I I ℂ) (n : ℕ) :
    blockBits F ρ (n+1) = ∑ a, blockBits F (F a ρ) n := by
  rw [blockBits,word_sum_succ]
  simp only [forward_step,blockBits]

theorem blockBits_split (F : Bool → MatMap I) (ρ : Matrix I I ℂ) (n k : ℕ) :
    blockBits F ρ (n+k) = ∑ x, blockBits F (forward F k x ρ) n := by
  induction k generalizing ρ with
  | zero => simp [forward]
  | succ k ih =>
    rw [← Nat.add_assoc,blockBits_succ,word_sum_succ]
    simp only [ih,forward_step]

theorem pureBits {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (x : Word K) (q : ℝ) (n : ℕ) :
    blockBits (registerMap m bias) (pureRegister x q) n =
      termBits q + q * (n * binaryBits bias) := by
  induction n generalizing x q with
  | zero =>
    simp [blockBits,forward,pureRegister, Matrix.trace_single_eq_same]
  | succ n ih =>
    rw [blockBits_succ]
    simp only [registerMap_pure hb hu, ih, termBits_mul, sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, outgoing, nextBits, Nat.cast_succ]
    ring

theorem uniformBits (K : ℕ) : ∑ _x : Word K, termBits (1/2^K) = K := by
  have two : (1 : ℝ) < 2 := by norm_num
  have hg : Real.logb 2 2 = 1 := div_self (Real.log_pos two).ne'
  simp only [termBits, one_div, Real.logb_inv, Real.logb_pow, hg, mul_one, neg_neg]
  simpa only [one_div] using uniform_sum K K

theorem register_entropy (hK : m < K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (n : ℕ) :
    blockBits (registerMap m bias) (uniformRegister K) (n+K) =
      K + n * binaryBits bias := by
  rw [blockBits_split]
  simp only [stationary_block hK hb hu, pureBits hb hu, sum_add_distrib,
    uniformBits, uniform_sum]

/-- For a stationary law this is the mutual information of two
consecutive length-n blocks. -/
def adjacentInformation (F : Bool → MatMap I) (ρ : Matrix I I ℂ) (n : ℕ) : ℝ :=
  2 * blockBits F ρ n - blockBits F ρ (n+n)

theorem register_stabilizes (hK : m < K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (n : ℕ) (hn : K ≤ n) :
    adjacentInformation (registerMap m bias) (uniformRegister K) n =
      K * (1 - binaryBits bias) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+K := ⟨n-K, by omega⟩
  rw [adjacentInformation, register_entropy hK hb hu,
    show k+K+(k+K)=(k+K+k)+K by omega, register_entropy hK hb hu]
  simp only [Nat.cast_add]
  ring

theorem register_joint_entropy (hK : m < K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1) :
    ∑ x : Word K, ∑ y, termBits (law m bias x y) = K + K * binaryBits bias := by
  refine Eq.trans ?_ (register_entropy hK hb hu K)
  rw [blockBits_split]
  simp only [blockBits, stationary_joint hK hb hu]

#print axioms termBits_mul
#print axioms nextBits
#print axioms blockBits_succ
#print axioms blockBits_split
#print axioms pureBits
#print axioms uniformBits
#print axioms register_entropy
#print axioms register_stabilizes
#print axioms register_joint_entropy

theorem uniform_ratio_bits {p : ℝ} (hp : 0 < p) (K : ℕ) :
    p * Real.logb 2 (p / ((1 / 2^K) * (1 / 2^K))) = 2 * K * p - termBits p := by
  have two : (1 : ℝ) < 2 := by norm_num
  have hg : Real.logb 2 2 = 1 := div_self (Real.log_pos two).ne'
  have hn : (1 : ℝ) / 2^K ≠ 0 := by positivity
  rw [Real.logb_div hp.ne' (mul_ne_zero hn hn), Real.logb_mul hn hn,
    one_div, Real.logb_inv, Real.logb_pow, hg, termBits]
  ring

theorem register_information (hK : m < K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1) :
    information (law (K:=K) m bias) = K * (1 - binaryBits bias) := by
  unfold information
  simp only [law_row hK,law_column hK,uniform_ratio_bits (law_pos hb hu _ _),
    sum_sub_distrib, ← Finset.mul_sum]
  have h : ∑ _x : Word K, (1 : ℝ) / 2^K = 1 := by
    simpa only [mul_one] using uniform_sum K 1
  rw [h,register_joint_entropy hK hb hu]
  ring

theorem adjacent_eq_information (hK : m < K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (n : ℕ) (hn : K ≤ n) :
    adjacentInformation (registerMap m bias) (uniformRegister K) n =
      information (law (K:=K) m bias) := by
  rw [register_stabilizes hK hb hu n hn, register_information hK hb hu]

#print axioms uniform_ratio_bits
#print axioms register_information
#print axioms adjacent_eq_information
end BlockEntropy

section GeneralModel
open Matrix
open scoped MatrixOrder ComplexOrder
variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]

abbrev Process := (n : ℕ) → Word n → ℝ

def process (F : Bool → MatMap I) (ρ : Matrix I I ℂ) : Process :=
  fun n w => (forward F n w ρ).trace.re

def realizes (I R : Type) [Fintype I] [DecidableEq I] [Fintype R]
    (P : Process) (z : ℝ) : Prop :=
  ∃ (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (M : Bool → R → Matrix I I ℂ),
    ρ.trace = 1 ∧
    (∑ a, ∑ r, M a r * ρ * (M a r)ᴴ = ρ) ∧
    (∑ a, ∑ r, (M a r)ᴴ * M a r = 1) ∧
    process (fun a => operation (M a)) ρ = P ∧
    z = entropyBits hρ.1.eigenvalues

def costs (P : Process) : Set ℝ :=
  {z | ∃ (I R : Type) (fi : Fintype I) (di : DecidableEq I) (fr : Fintype R),
    @realizes I R fi di fr P z}

def quantumCost (P : Process) : ℝ := sInf (costs P)

def joinWords {n : ℕ} : (k : ℕ) → Word k → Word n → Word (n+k)
  | 0, _, y => y
  | k+1, x, y => prepend (x 0) (joinWords k (fun i => x i.succ) y)

omit [Fintype I] [DecidableEq I] in
theorem forward_join (F : Bool → MatMap I) (ρ : Matrix I I ℂ)
    {n : ℕ} (k : ℕ) (x : Word k) (y : Word n) :
    forward F (n+k) (joinWords k x y) ρ = forward F n y (forward F k x ρ) := by
  induction k generalizing ρ with
  | zero => rfl
  | succ k ih =>
    change forward F (n+k+1) (prepend (x 0) (joinWords k (fun i => x i.succ) y)) ρ = _
    rw [forward_step, ih]
    rfl

omit [DecidableEq I] in
theorem joint_as_word (F : Bool → MatMap I) (ρ : Matrix I I ℂ)
    {K : ℕ} (x y : Word K) :
    (forward F K y (forward F K x ρ)).trace.re =
      process F ρ (K+K) (joinWords K x y) := by
  rw [process,forward_join]

def registerProcess (K m : ℕ) (bias : ℝ) : Process :=
  process (registerMap m bias) (uniformRegister K)

def observedInfo (P : Process) (n : ℕ) : ℝ :=
  2 * (∑ w, termBits (P n w)) - ∑ w, termBits (P (n+n) w)

open Filter Topology

/-- The limit on the stationary processes below exists by exact stabilization. -/
def excess (P : Process) : ℝ := limUnder atTop (observedInfo P)

theorem register_excess {K m : ℕ} (hK : m < K) {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1) :
    excess (registerProcess K m bias) = information (law (K:=K) m bias) := by
  have ht : Tendsto (observedInfo (registerProcess K m bias)) atTop
      (𝓝 (information (law (K:=K) m bias))) := by
    refine tendsto_const_nhds.congr' ?_
    exact eventually_atTop.mpr ⟨K, fun n hn => (adjacent_eq_information hK hb hu n hn).symm⟩
  exact ht.limUnder_eq

theorem register_cost_nonempty {K m : ℕ} (hK : m < K)
    {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1) :
    (costs (registerProcess K m bias)).Nonempty := by
  refine ⟨entropyBits (uniform_positive K).1.eigenvalues, Word K, Word K,
    inferInstance, inferInstance, inferInstance, uniformRegister K, uniform_positive K,
    registerKraus m bias, uniform_trace K, ?_, register_complete hb hu, rfl, rfl⟩
  exact register_stationary hK hb hu

theorem register_lower {K : ℕ} (s : ℕ) (hs : 0 < s) (hK : K = 3 * width s) :
    2^(2*s) / 256 ≤ quantumCost (registerProcess K (width s) (tilt s)) := by
  have hm : 0 < width s := Nat.two_pow_pos _
  have hk : width s < K := by omega
  have hp := tilt_pos s
  have hu := tilt_lt s hs
  apply le_csInf (register_cost_nonempty hk hp.le hu)
  rintro z ⟨J,T,fi,di,fr,ρ,hρ,M,_,hstat,htp,he,hz⟩
  rw [hz]
  refine (stationary_kraus_separation s hs hK ρ hρ M hstat htp ?_).2.2
  intro x y
  rw [joint_as_word, he]
  exact (joint_as_word _ _ x y).symm.trans (stationary_joint hk hp.le hu x y)

theorem register_upper {K : ℕ} (s : ℕ) (hs : 0 < s) (hK : K = 3 * width s) :
    0 ≤ excess (registerProcess K (width s) (tilt s)) ∧
    excess (registerProcess K (width s) (tilt s)) * Real.log 2 ≤ 3 / 2^(2*s) := by
  have hm : 0 < width s := Nat.two_pow_pos _
  have hk : width s < K := by omega
  have hp := tilt_pos s
  have hu := tilt_lt s hs
  rw [register_excess hk hp.le hu]
  refine ⟨information_lower hk hp.le hu, (information_upper hk hp.le hu).trans (le_of_eq ?_)⟩
  rw [hK, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, scale_identity]
  ring

/-- Indexing starts at 1 in the estimates, so every member has positive transitions. -/
def source (n : ℕ) : Process :=
  registerProcess (3 * width (n+1)) (width (n+1)) (tilt (n+1))

theorem source_realizable (n : ℕ) : (costs (source n)).Nonempty := by
  have hm : 0 < width (n+1) := Nat.two_pow_pos _
  exact register_cost_nonempty (by omega : width (n+1) < 3 * width (n+1))
    (tilt_pos _).le (tilt_lt _ (by omega))

theorem growth : Tendsto (fun n : ℕ => (2 : ℝ)^(2*(n+1))) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  intro n
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)

theorem vanishing_excess : Tendsto (fun n => excess (source n)) atTop (𝓝 0) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : Tendsto (fun n : ℕ => (3 / (2:ℝ)^(2*(n+1))) / Real.log 2) atTop (𝓝 0) := by
    simpa only [zero_div] using (growth.const_div_atTop 3).div_const (Real.log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he ?_ ?_
  · intro n
    exact (register_upper (n+1) (by omega) rfl).1
  · intro n
    exact (le_div_iff₀ hl).mpr (register_upper (n+1) (by omega) rfl).2

theorem divergent_cost : Tendsto (fun n => quantumCost (source n)) atTop atTop := by
  apply tendsto_atTop_mono _ (growth.atTop_div_const (by norm_num : (0:ℝ) < 256))
  intro n
  exact register_lower (n+1) (by omega) rfl

theorem separation :
    (∀ n, (costs (source n)).Nonempty) ∧
    Tendsto (fun n => excess (source n)) atTop (𝓝 0) ∧
    Tendsto (fun n => quantumCost (source n)) atTop atTop :=
  ⟨source_realizable,vanishing_excess,divergent_cost⟩

#print axioms forward_join
#print axioms joint_as_word
#print axioms register_excess
#print axioms register_cost_nonempty
#print axioms register_lower
#print axioms register_upper
#print axioms source_realizable
#print axioms growth
#print axioms vanishing_excess
#print axioms divergent_cost
#print axioms separation
end GeneralModel

section Stationarity
open Matrix
open scoped MatrixOrder ComplexOrder
variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]

/-- Word-law consistency at both ends, with the mass of the empty word fixed.
Together with nonnegativity these are the stationary finite-dimensional laws. -/
def Consistent (P : Process) : Prop :=
  (∀ w, P 0 w = 1) ∧
  (∀ n m (x : Word n), ∑ y : Word m, P (m+n) (joinWords n x y) = P n x) ∧
  (∀ n m (y : Word m), ∑ x : Word n, P (m+n) (joinWords n x y) = P m y)

omit [DecidableEq I] in
theorem consistent_left (F : Bool → MatMap I) (ρ : Matrix I I ℂ)
    (hs : ∑ a, F a ρ = ρ) (n m : ℕ) (y : Word m) :
    ∑ x : Word n, process F ρ (m+n) (joinWords n x y) = process F ρ m y := by
  simp only [process, forward_join, ← Complex.re_sum, ← Matrix.trace_sum,
    ← map_sum, forward_sum F ρ hs]

theorem consistent_right (F G : Bool → MatMap I) (ρ : Matrix I I ℂ)
    (hd : ∀ a X Z, (F a X * Z).trace = (X * G a Z).trace)
    (hu : ∑ a, G a 1 = 1) (n m : ℕ) (x : Word n) :
    ∑ y : Word m, process F ρ (m+n) (joinWords n x y) = process F ρ n x := by
  have hh (y : Word m) : process F ρ (m+n) (joinWords n x y) =
      (forward F n x ρ * backward G m y 1).trace.re := by
    rw [process,forward_join,← word_dual F G hd,Matrix.mul_one]
  simp only [hh, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
    backward_sum G hu, Matrix.mul_one]
  rfl

theorem costs_consistent (P : Process) (h : (costs P).Nonempty) : Consistent P := by
  obtain ⟨_, J,T,fi,di,fr,ρ,_,M,htr,hstat,htp,rfl,_⟩ := h
  refine ⟨?_, consistent_right _ (fun a => operation (fun r => (M a r)ᴴ)) _
    (fun a => operation_dual (M a)) ?_,consistent_left _ _ hstat⟩
  · intro w
    simp [process,forward,htr]
  · simp only [operation_apply, Matrix.mul_one, Matrix.conjTranspose_conjTranspose, htp]

variable {K m : ℕ}

def future (m : ℕ) (bias : ℝ) (x : Word K) : Process :=
  process (registerMap m bias) (pureRegister x 1)

theorem register_evolves {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (n : ℕ) (w : Word n) (x : Word K) (q : ℝ) (hq : 0 < q) :
    ∃ (z : Word K) (r : ℝ), 0 < r ∧
      forward (registerMap m bias) n w (pureRegister x q) = pureRegister z r := by
  induction n generalizing x q with
  | zero => exact ⟨x,q,hq,rfl⟩
  | succ n ih =>
    rw [forward, LinearMap.comp_apply, registerMap_pure hb hu]
    exact ih _ _ _ (mul_pos hq (nextWeight_pos hb hu _ _))

theorem register_full_support {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (n : ℕ) (w : Word n) : 0 < registerProcess K m bias n w := by
  unfold registerProcess process
  rw [uniform_decomposition,map_sum,Matrix.trace_sum,Complex.re_sum]
  apply sum_pos
  · intro x _
    obtain ⟨z,r,hr,he⟩ := register_evolves (m:=m) hb hu n w x (1/2^K) (by positivity)
    rw [he,pureRegister, Matrix.trace_single_eq_same, Complex.ofReal_re]
    exact hr
  · exact ⟨fun _ => false,mem_univ _⟩

theorem resets_after_block {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    {n : ℕ} (u : Word n) (x : Word K) :
    forward (registerMap m bias) K x
      (forward (registerMap m bias) n u (uniformRegister K)) =
        pureRegister x (registerProcess K m bias (K+n) (joinWords n u x)) := by
  let F := registerMap (K:=K) m bias
  let term := fun z : Word K =>
    forward F K x (forward F n u (pureRegister z (1/2^K)))
  have ht (z : Word K) : term z = pureRegister x (term z).trace.re := by
    obtain ⟨v,q,_,he⟩ := register_evolves (m:=m) hb hu n u z (1/2^K) (by positivity)
    have hw : segment x 0 K = x := by funext i; simp [segment,bit]
    have hr := path_run (m:=m) hb hu v x 0 K (by omega) q
    rw [hw,register_zero,zero_add,register_terminal] at hr
    dsimp [term,F]
    rw [he,hr]
    simp only [pureRegister, Matrix.trace_single_eq_same, Complex.ofReal_re]
  rw [registerProcess,process,forward_join,uniform_decomposition,map_sum,map_sum,
    Matrix.trace_sum,Complex.re_sum,← pure_sum]
  exact sum_congr rfl fun z _ => ht z

theorem suffix_prediction {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    {n l : ℕ} (u : Word n) (x : Word K) (y : Word l) :
    registerProcess K m bias (l+(K+n)) (joinWords (K+n) (joinWords n u x) y) =
      registerProcess K m bias (K+n) (joinWords n u x) * future m bias x l y := by
  let q := registerProcess K m bias (K+n) (joinWords n u x)
  have he : pureRegister x q = (q : ℂ) • pureRegister x 1 := by
    simp [pureRegister, Matrix.smul_single]
  change process _ _ _ _ = q * _
  rw [process,forward_join,forward_join,resets_after_block hb hu,he,map_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

theorem future_weight {bias : ℝ} (hb : 0 ≤ bias) (hu : bias < 1)
    (x y : Word K) (j : ℕ) (hj : j ≤ K) :
    future m bias x j (segment y 0 j) = pathWeight m bias x y 0 j := by
  have he := path_run (m:=m) hb hu x y 0 j (by omega) 1
  rw [register_zero] at he
  rw [future,process,he,pureRegister, Matrix.trace_single_eq_same, Complex.ofReal_re,one_mul]

theorem path_extend (bias : ℝ) (x y : Word K) (j : Fin K) :
    pathWeight m bias x y 0 (j.val+1) =
      pathWeight m bias x y 0 j.val * nextWeight m bias (registerAt x y j.val) (y j) := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  simp [bit]

theorem future_injective (hK : m < K) {bias : ℝ} (hb : 0 < bias) (hu : bias < 1) :
    Function.Injective (future (K:=K) m bias) := by
  intro x z he
  by_contra hn
  obtain ⟨j,hj⟩ := predictive_distinction hK hb hn
  let y : Word K := fun _ => false
  have eq (n : ℕ) (hn' : n ≤ K) :
      pathWeight m bias x y 0 n = pathWeight m bias z y 0 n := by
    rw [← future_weight hb.le hu x y n hn', ← future_weight hb.le hu z y n hn', he]
  have hi := eq (j.val+1) j.isLt
  rw [path_extend,path_extend,eq j.val j.isLt.le] at hi
  have hp : 0 < pathWeight m bias z y 0 j.val :=
    prod_pos fun _ _ => nextWeight_pos hb.le hu _ _
  exact hj y (mul_left_cancel₀ hp.ne' hi)

theorem future_count (hK : m < K) {bias : ℝ} (hb : 0 < bias) (hu : bias < 1) :
    (Set.range (future (K:=K) m bias)).ncard = 2^K := by
  rw [Set.ncard_range_of_injective (future_injective hK hb hu),
    Nat.card_eq_fintype_card,word_card]
#print axioms consistent_left
#print axioms consistent_right
#print axioms costs_consistent
#print axioms register_evolves
#print axioms register_full_support
#print axioms resets_after_block
#print axioms suffix_prediction
#print axioms future_weight
#print axioms path_extend
#print axioms future_injective
#print axioms future_count
end Stationarity

section Main
open Filter Topology

/-- All K-bit suffixes occur and give distinct predictions, with no
further dependence on a finite prefix preceding the suffix. -/
def PredictiveSuffixes (P : Process) (K : ℕ) : Prop :=
  ∃ Q : Word K → Process, Function.Injective Q ∧
    (Set.range Q).ncard = 2^K ∧
    ∀ (n l : ℕ) (u : Word n) (x : Word K) (y : Word l),
      P (l+(K+n)) (joinWords (K+n) (joinWords n u x) y) =
      P (K+n) (joinWords n u x) * Q x l y

def orderOfSource (n : ℕ) : ℕ := 3 * width (n+1)

theorem source_stationary (n : ℕ) : Consistent (source n) :=
  costs_consistent _ (source_realizable n)

theorem source_support (n k : ℕ) (w : Word k) : 0 < source n k w :=
  register_full_support (tilt_pos _).le (tilt_lt (n+1) (by omega)) k w

theorem source_suffixes (n : ℕ) : PredictiveSuffixes (source n) (orderOfSource n) := by
  have hm : 0 < width (n+1) := Nat.two_pow_pos _
  have hk : width (n+1) < orderOfSource n := by unfold orderOfSource; omega
  have hp := tilt_pos (n+1)
  have hu := tilt_lt (n+1) (by omega)
  exact ⟨future _ _, future_injective hk hp hu, future_count hk hp hu,
    fun _ _ u x y => suffix_prediction hp.le hu u x y⟩

theorem source_uniform (n : ℕ) (w : Word (orderOfSource n)) :
    source n (orderOfSource n) w = 1 / 2 ^ orderOfSource n := by
  have hm : 0 < width (n+1) := Nat.two_pow_pos _
  have hk : width (n+1) < orderOfSource n := by unfold orderOfSource; omega
  change (forward (registerMap (width (n+1)) (tilt (n+1))) (orderOfSource n) w
    (uniformRegister (orderOfSource n))).trace.re = _
  rw [stationary_block hk (tilt_pos _).le (tilt_lt _ (by omega)),pureRegister,
    Matrix.trace_single_eq_same,Complex.ofReal_re]

theorem uniform_prefix {P : Process} (h : Consistent P) {k K : ℕ} (hk : k ≤ K)
    (hu : ∀ w : Word K, P K w = 1 / 2^K) (x : Word k) :
    P k x = 1 / 2^k := by
  obtain ⟨m,rfl⟩ : ∃ m, K = m+k := ⟨K-k,by omega⟩
  rw [← h.2.1 k m x]
  simp only [hu, sum_const, card_univ, word_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_add]
  field_simp

theorem fixed_word_limit (k : ℕ) (x : Word k) :
    ∀ᶠ n in atTop, source n k x = 1 / 2^k := by
  refine eventually_atTop.mpr ⟨k, ?_⟩
  intro n hn
  have hm := width_ge (n+1)
  have hh : k ≤ orderOfSource n := by unfold orderOfSource; omega
  exact uniform_prefix (source_stationary n) hh (source_uniform n) x

/-- The modeled process is a family of stationary binary word laws.
Cost is the infimum over all finite exact Kraus realizations. -/
theorem binary_counterexample :
    (∀ n, (costs (source n)).Nonempty ∧ Consistent (source n) ∧
      (∀ k w, 0 < source n k w) ∧ PredictiveSuffixes (source n) (orderOfSource n)) ∧
    (∀ k (w : Word k), ∀ᶠ n in atTop, source n k w = 1 / 2^k) ∧
    Tendsto (fun n => excess (source n)) atTop (𝓝 0) ∧
    Tendsto (fun n => quantumCost (source n)) atTop atTop :=
  ⟨fun n => ⟨source_realizable n,source_stationary n,source_support n,source_suffixes n⟩,
    fixed_word_limit,vanishing_excess,divergent_cost⟩

#print axioms source_stationary
#print axioms source_support
#print axioms source_suffixes
#print axioms source_uniform
#print axioms uniform_prefix
#print axioms fixed_word_limit
#print axioms binary_counterexample
end Main

section Rates
open Filter Topology

/-- Elementary bounds with the same quadratic leading term. -/
theorem binary_rate {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    x^2 * (1 - 1 / (2 * (1 - x^2))) ≤ (1-binaryBits x) * Real.log 2 ∧
    (1-binaryBits x) * Real.log 2 ≤ x^2 * (1 / (1-x) - 1/2) := by
  have hp : 0 < 1+x := by linarith
  have hm : 0 < 1-x := by linarith
  have hq : 0 < 1-x^2 := by nlinarith [mul_pos hp hm]
  have h2 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have he : (1-binaryBits x) * Real.log 2 =
      (Real.log (1-x^2) + x * Real.log ((1+x)/(1-x))) / 2 := by
    have hg : Real.log (1-x^2) = Real.log (1+x) + Real.log (1-x) := by
      rw [← Real.log_mul hp.ne' hm.ne',show (1+x)*(1-x)=1-x^2 by ring]
    rw [hg,Real.log_div hp.ne' hm.ne']
    unfold binaryBits termBits Real.logb
    rw [Real.log_div hp.ne' (by norm_num : (2:ℝ) ≠ 0),
        Real.log_div hm.ne' (by norm_num : (2:ℝ) ≠ 0)]
    field_simp
    ring
  have hr : 0 < (1+x)/(1-x) := div_pos hp hm
  have ho : 1 + 2*x/(1-x) = (1+x)/(1-x) := by field_simp; ring
  have hl : 2*x ≤ Real.log ((1+x)/(1-x)) := by
    have h := Real.le_log_one_add_of_nonneg (by positivity : 0 ≤ 2*x/(1-x))
    rw [ho] at h
    convert h using 1
    field_simp
    ring
  have hb : -x^2/(1-x^2) ≤ Real.log (1-x^2) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at h
    have eq : (1-x^2)⁻¹ - 1 = x^2/(1-x^2) := by field_simp; ring
    rw [eq] at h
    rw [neg_div]
    linarith only [h]
  rw [he]
  constructor
  · have hy : x^2 * (1 - 1 / (2 * (1 - x^2))) =
        (2*x^2 + -x^2/(1-x^2))/2 := by field_simp; ring
    rw [hy]
    linarith only [hb,mul_le_mul_of_nonneg_left hl hx]
  · have h := Real.log_le_sub_one_of_pos hr
    rw [← ho,add_sub_cancel_left] at h
    have hy : x^2 * (1 / (1-x) - 1/2) = (-x^2 + x*(2*x/(1-x)))/2 := by
      field_simp
      ring
    rw [hy]
    rw [← ho]
    linarith only [Real.log_le_sub_one_of_pos hq,mul_le_mul_of_nonneg_left h hx]

/-- At the dyadic parameter s, the exact excess is asymptotic to
3·2^(-2s)/(2 ln 2). -/
theorem register_rate {K : ℕ} (s : ℕ) (hs : 0 < s) (hK : K = 3 * width s) :
    3 * (1 - 1 / (2 * (1 - tilt s ^ 2))) ≤
      excess (registerProcess K (width s) (tilt s)) * Real.log 2 * 2^(2*s) ∧
    excess (registerProcess K (width s) (tilt s)) * Real.log 2 * 2^(2*s) ≤
      3 * (1 / (1-tilt s) - 1/2) := by
  have hm : 0 < width s := Nat.two_pow_pos _
  have hk : width s < K := by omega
  have hp := tilt_pos s
  have hu := tilt_lt s hs
  obtain ⟨hl,hr⟩ := binary_rate hp.le hu
  rw [register_excess hk hp.le hu,register_information hk hp.le hu]
  have hid : (K:ℝ) * (2:ℝ)^(2*s) * tilt s ^ 2 = 3 := by
    rw [hK,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ = 3 * ((width s : ℝ) * tilt s ^ 2) * (2:ℝ)^(2*s) := by ring
      _ = 3 := by rw [scale_identity]; field_simp
  have ha : 0 ≤ (K:ℝ) * (2:ℝ)^(2*s) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hl ha
  have h2 := mul_le_mul_of_nonneg_left hr ha
  rw [← mul_assoc, hid] at h1
  rw [← mul_assoc _ (tilt s ^ 2), hid] at h2
  constructor
  · linarith only [h1]
  · linarith only [h2]

theorem tilt_zero : Tendsto (fun n => tilt (n+1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2 : ℝ)^(3*(n+1))) atTop atTop := by
    apply tendsto_atTop_mono _ growth
    exact fun _ => pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
  simpa only [tilt] using h.const_div_atTop 1

theorem excess_rate : Tendsto (fun n => excess (source n) * Real.log 2 * 2^(2*(n+1)))
    atTop (𝓝 (3/2)) := by
  have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hl := (one.sub (one.div (((one.sub (tilt_zero.pow 2)).const_mul 2))
    (by norm_num))).const_mul 3
  have hu := ((one.div (one.sub tilt_zero) (by norm_num)).sub
    (tendsto_const_nhds (x:=(1:ℝ)/2))).const_mul 3
  rw [show (3:ℝ) * (1 - 1 / (2 * (1 - 0^2))) = 3/2 by norm_num] at hl
  rw [show (3:ℝ) * (1 / (1 - 0) - 1/2) = 3/2 by norm_num] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
  · exact fun n => (register_rate (n+1) (by omega) rfl).1
  · exact fun n => (register_rate (n+1) (by omega) rfl).2

/-- Logarithmic dependence on the number of predictive suffixes is
necessary in an upper bound proportional to excess. -/
theorem logarithmic_obstruction (n : ℕ) :
    excess (source n) * Real.log 2 *
      Real.logb 2 ((2:ℝ)^orderOfSource n) ≤ 2304 * quantumCost (source n) := by
  have hlog : Real.logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [Real.logb_pow,hlog,mul_one]
  let s := n+1
  have hh : 0 < s := by unfold s; omega
  have hu := (register_upper s hh rfl).2
  have hl := register_lower s hh rfl
  change excess (registerProcess (3*width s) (width s) (tilt s)) * Real.log 2 *
    ((3 * width s : ℕ) : ℝ) ≤ 2304 * quantumCost (registerProcess (3*width s) (width s) (tilt s))
  refine le_trans (mul_le_mul_of_nonneg_right hu (by positivity)) ?_
  have he : (3:ℝ) / 2^(2*s) * ((3 * width s : ℕ) : ℝ) = 9 * 2^(2*s) := by
    unfold width
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
        show 4*s = 2*s+2*s by omega,pow_add]
    field_simp
    ring
  rw [he]
  linarith only [hl]

#print axioms binary_rate
#print axioms register_rate
#print axioms tilt_zero
#print axioms excess_rate
#print axioms logarithmic_obstruction
end Rates

end
end VanishingExcess
