module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Tactic

@[expose] public section

/-! Global rigidity of the two algebraic integers used in the proof. -/
namespace Transversality.Global

open NumberField
variable {K : Type*} [Field K] [NumberField K]

/-- An algebraic integer with nonzero norm cannot have one conjugate strictly
inside the unit disk while all the others are in the closed disk. -/
theorem all_embeddings_norm_one {x : K} (hx : x ≠ 0) (hint : IsIntegral ℤ x)
    (hle : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 1) (φ : K →+* ℂ) : ‖φ x‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := Embeddings.pow_eq_one_of_norm_le_one K ℂ hx hint hle
  exact Complex.norm_eq_one_of_pow_eq_one (by simpa using congrArg φ hpow) hn.ne'

/-- Equality in the unit-disk diameter bound singles out its opposite endpoint. -/
theorem antipodal {u : ℂ} (hu : ‖u‖ = 1) (hd : ‖u - 1‖ = 2) : u = -1 := by
  have hu' := Complex.sq_norm u
  have hd' := Complex.sq_norm (u - 1)
  rw [hu] at hu'
  rw [hd] at hd'
  simp [Complex.normSq_apply] at hu' hd'
  have hre : u.re = -1 := by nlinarith
  have him : u.im = 0 := by nlinarith [sq_nonneg u.im]
  apply Complex.ext <;> simp [hre, him]

/-- The arithmetic reduction: a nontrivial root of unity congruent to one
modulo an integer numerator at least two forces the exceptional quadratic seam.
The hypothesis is the global integrality deduced from all places over `M`. -/
theorem exceptional_seam {η : K} {M k : ℕ} (hM : 2 ≤ M) (hk : k ≠ 0)
    (hη : η ^ k = 1) (hneq : η ≠ 1) (hint : IsIntegral ℤ ((η - 1) / M))
    (φ : K →+* ℂ) : M = 2 ∧ η = -1 := by
  have hMpos : 0 < M := by omega
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (M : K) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hu (ψ : K →+* ℂ) : ‖ψ η‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by simpa using congrArg ψ hη) hk
  have hb (ψ : K →+* ℂ) : ‖ψ η - 1‖ ≤ 2 := by
    simpa [hu, one_add_one_eq_two] using (norm_sub_le (ψ η) 1)
  have hform (ψ : K →+* ℂ) : ‖ψ ((η - 1) / M)‖ = ‖ψ η - 1‖ / (M : ℝ) := by
    simp
  have hall (ψ : K →+* ℂ) : ‖ψ ((η - 1) / M)‖ ≤ 1 := by
    rw [hform, div_le_one (by positivity)]
    exact (hb ψ).trans hMr
  have hone := all_embeddings_norm_one (div_ne_zero (sub_ne_zero.mpr hneq) hM0) hint hall φ
  rw [hform, div_eq_one_iff_eq (by positivity)] at hone
  have hM2r : (M : ℝ) = 2 := le_antisymm (hone ▸ hb φ) hMr
  have hM2 : M = 2 := by exact_mod_cast hM2r
  have hneg := antipodal (hu φ) (hone.trans hM2r)
  exact ⟨hM2, φ.injective (by simpa using hneg)⟩

omit [NumberField K] in
/-- The factor left in a branch multiplier after removing `p/q` is integral. -/
theorem branch_ratio_integral {x y a : K} {p q : ℕ} (hq : 0 < q) (hp : q ≤ p)
    (hx : x ≠ 0) (hint : IsIntegral ℤ x) (hstep : (y - a) ^ q = x ^ p) :
    IsIntegral ℤ ((y - a) / x) := by
  apply IsIntegral.of_pow hq
  have hpow : ((y - a) / x) ^ q = x ^ (p - q) := by
    rw [div_pow, hstep, div_eq_iff (pow_ne_zero _ hx), ← pow_add, Nat.sub_add_cancel hp]
  rw [hpow]
  exact hint.pow _

/-- Clearing `d^j` in the inhomogeneous derivative recurrence leaves the
constant `d^j` plus an integral multiple of the reduced numerator `M`. -/
theorem scaled_velocity {M d : ℕ} (hd : d ≠ 0) {S V : ℕ → K}
    (hs : ∀ j, IsIntegral ℤ (S j)) (hv : V 0 = 1)
    (hr : ∀ j, V (j+1) = 1 + ((M : K)/d) * S j * V j) (j : ℕ) :
    ∃ L : K, IsIntegral ℤ L ∧ (d : K)^j * V j = (d : K)^j + M * L := by
  induction j with
  | zero => exact ⟨0, isIntegral_zero, by simp [hv]⟩
  | succ j ih =>
    obtain ⟨L, hL, heq⟩ := ih
    refine ⟨S j * ((d : K)^j + M * L), (hs j).mul (((isIntegral_natCast d).pow j).add
      ((isIntegral_natCast M).mul hL)), ?_⟩
    have hd' : (d : K) ≠ 0 := by exact_mod_cast hd
    rw [hr, pow_succ]
    field_simp [hd']
    linear_combination ((M : K) * S j) * heq

/-- Bezout's identity detects integrality from two coprime integer multiples. -/
theorem integral_of_coprime_multiples {b c : ℕ} {x : K} (hc : Nat.Coprime b c)
    (hb : IsIntegral ℤ ((b : K) * x)) (hx : IsIntegral ℤ ((c : K) * x)) : IsIntegral ℤ x := by
  obtain ⟨u, v, huv⟩ := hc.isCoprime
  have heq : (u : K) * b + (v : K) * c = 1 := by exact_mod_cast huv
  have hh : (u : K) * ((b : K)*x) + (v : K) * ((c : K)*x) = x := by
    linear_combination x * heq
  exact hh ▸ (((isIntegral_intCast u).mul hb).add ((isIntegral_intCast v).mul hx))

/-- In a field containing the marked branch data, tangency of two iterates
forces the reduced numerator to be `2` and their closing ratio to be `-1`.
The input `S` is the integral branch ratio certified by `branch_ratio_integral`. -/
theorem tangency_forces_quadratic {M d k A B : ℕ} {η : K} {S V : ℕ → K}
    (hM : 2 ≤ M) (hd : d ≠ 0) (hc : Nat.Coprime d M) (hk : k ≠ 0)
    (hη : η ^ k = 1) (hne : η ≠ 1) (hs : ∀ j, IsIntegral ℤ (S j))
    (hv : V 0 = 1) (hr : ∀ j, V (j+1) = 1 + ((M : K)/d) * S j * V j)
    (ht : V B = η * V A) (φ : K →+* ℂ) : M = 2 ∧ η = -1 := by
  have hM0 : (M : K) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have heint : IsIntegral ℤ η := IsIntegral.of_pow (Nat.pos_of_ne_zero hk) (hη ▸ isIntegral_one)
  obtain ⟨L, hL, hA⟩ := scaled_velocity hd hs hv hr A
  obtain ⟨P, hP, hB⟩ := scaled_velocity hd hs hv hr B
  apply exceptional_seam hM hk hη hne _ φ
  apply integral_of_coprime_multiples (hc.pow_left (A+B))
  · have hclear : ((d^(A+B) : ℕ) : K) * ((η-1)/M) = (d : K)^A*P - η*(d : K)^B*L := by
      push_cast
      rw [pow_add, ht] at *
      field_simp [hM0]
      linear_combination (d : K)^A * hB - (d : K)^B * η * hA
    rw [hclear]
    exact (((isIntegral_natCast d).pow A).mul hP).sub ((heint.mul ((isIntegral_natCast d).pow B)).mul hL)
  · field_simp [hM0]
    exact heint.sub isIntegral_one

#print axioms branch_ratio_integral
#print axioms scaled_velocity
#print axioms integral_of_coprime_multiples
#print axioms tangency_forces_quadratic
#print axioms all_embeddings_norm_one
#print axioms antipodal
#print axioms exceptional_seam
end Transversality.Global
