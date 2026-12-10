module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Tactic

@[expose] public section

/-! The actual finite reduction of a number field's ring of integers modulo two. -/
namespace Transversality.ModTwo
open NumberField
variable (K : Type*) [Field K] [NumberField K]

abbrev Reduction := (𝓞 K) ⧸ (Ideal.span ({(2 : 𝓞 K)} : Set (𝓞 K)))

noncomputable def reduce : (𝓞 K) →+* Reduction K := Ideal.Quotient.mk _

instance : Finite (Reduction K) := Ring.HasFiniteQuotients.finiteQuotient (by simp)

theorem two_nonunit : ¬ IsUnit (2 : 𝓞 K) := by
  intro h
  have hh := h.map (Algebra.norm ℤ (S := 𝓞 K))
  have heq : Algebra.norm ℤ (2 : 𝓞 K) = (2 : ℤ) ^ Module.finrank ℤ (𝓞 K) := by
    simpa using Algebra.norm_algebraMap (S := 𝓞 K) (2 : ℤ)
  rw [heq, isUnit_pow_iff (Module.finrank_pos.ne')] at hh
  norm_num [Int.isUnit_iff] at hh

omit [NumberField K] in
@[simp] theorem reduce_eq_zero (x : 𝓞 K) : reduce K x = 0 ↔ (2 : 𝓞 K) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

instance : CharP (Reduction K) 2 := by
  have htwo : (2 : Reduction K) = 0 := by
    simpa only [map_ofNat] using (reduce_eq_zero K 2).2 (dvd_refl _)
  apply ringChar.of_eq
  apply Or.resolve_left ((Nat.dvd_prime Nat.prime_two).mp (ringChar.dvd htwo))
  intro h
  let _ : CharP (Reduction K) 1 := ringChar.of_eq h
  have hone : reduce K 1 = 0 := by
    rw [map_one]
    simpa only [Nat.cast_one] using CharP.cast_eq_zero (Reduction K) 1
  exact two_nonunit K (isUnit_iff_dvd_one.mpr ((reduce_eq_zero K 1).mp hone))

#print axioms two_nonunit
#print axioms reduce_eq_zero
end Transversality.ModTwo
