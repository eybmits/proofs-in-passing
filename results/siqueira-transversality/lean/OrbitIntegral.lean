module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Tactic

@[expose] public section

/-! # Integrality of every finite critical orbit of the power correspondence

The proof works over an arbitrary field. In a valuation in which the initial critical value
is large, the orbit increases strictly and cannot close. The intersection-of-valuation-rings
characterization then yields integrality over the rational integers, without assuming
algebraicity at the outset.
-/
namespace Transversality.OrbitIntegral

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- Every valuation is at most one on a finite critical orbit with expanding exponent ratio. -/
theorem valuation_le_one (v : Valuation K Γ) {p q : ℕ} (hq : 0 < q) (hpq : q < p)
    {a : K} (z : ℕ → K) (z0 : z 0 = a)
    (step : ∀ i, (z (i+1)-a)^q = z i^p)
    {s t : ℕ} (hst : s < t) (closed : z s = z t) (i : ℕ) : v (z i) ≤ 1 := by
  have E (j : ℕ) : v (z (j+1)-a)^q = v (z j)^p := by
    simpa only [map_pow] using congrArg v (step j)
  have va : v a ≤ 1 := by
    by_contra! h
    have grow (j : ℕ) (hj : v a ≤ v (z j)) : v (z j) < v (z (j+1)) := by
      have hpow := pow_lt_pow_right₀ (lt_of_lt_of_le h hj) hpq
      rw [← E j] at hpow
      have diff : v (z j) < v (z (j+1)-a) :=
        (pow_lt_pow_iff_left₀ zero_le zero_le hq.ne').mp hpow
      have eq : v (z (j+1)) = v (z (j+1)-a) := by
        simpa only [sub_add_cancel] using v.map_add_eq_of_lt_left (lt_of_le_of_lt hj diff)
      exact eq.symm ▸ diff
    have lower (j : ℕ) : v a ≤ v (z j) := by
      induction j with
      | zero => simp [z0]
      | succ j ih => exact ih.trans (grow j ih).le
    have mono : StrictMono (fun j => v (z j)) := strictMono_nat_of_lt_succ fun j => grow j (lower j)
    exact (mono hst).ne (congrArg v closed)
  induction i with
  | zero => simpa [z0] using va
  | succ i ih =>
    have hpow : v (z (i+1)-a)^q ≤ 1^q := by rw [E, one_pow]; exact pow_le_one₀ zero_le ih
    have hd := le_of_pow_le_pow_left₀ hq.ne' zero_le hpow
    have hh := v.map_add_le hd va
    simpa using hh

/-- All entries are algebraic integers. No pre-existing number-field model is needed. -/
theorem isIntegral {p q : ℕ} (hq : 0 < q) (hpq : q < p) {a : K}
    (z : ℕ → K) (z0 : z 0 = a) (step : ∀ i, (z (i+1)-a)^q = z i^p)
    {s t : ℕ} (hst : s < t) (closed : z s = z t) (i : ℕ) : IsIntegral ℤ (z i) := by
  change z i ∈ (integralClosure ℤ K).toSubring
  by_contra hx
  obtain ⟨V, _, hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
  exact hn (V.mem_of_valuation_le_one _ (valuation_le_one V.valuation hq hpq z z0 step hst closed i))


/-- Eventual periodicity gives finiteness of the set of marked values. -/
theorem finite_range {X : Type*} (z : ℕ → X) {s n : ℕ} (hn : 0 < n)
    (periodic : ∀ i, s ≤ i → z (i+n) = z i) : (Set.range z).Finite := by
  let T := Finset.range (s+n)
  have reduce (i : ℕ) : ∃ j < s+n, z j = z i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hlt : i < s+n
      · exact ⟨i,hlt,rfl⟩
      · obtain ⟨j,hj,hij⟩ := ih (i-n) (by omega)
        refine ⟨j,hj,hij.trans ?_⟩
        have e := periodic (i-n) (by omega)
        simpa [Nat.sub_add_cancel (by omega : n ≤ i)] using e.symm
  apply (T.finite_toSet.image z).subset
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,hj,hv⟩ := reduce i
  exact ⟨j, by simpa [T] using hj, hv⟩

/-- A number subfield of the ambient field contains the entire periodic portrait,
with the marked entries explicitly lifted to the subfield. -/
theorem numberFieldModel [CharZero K] {p q : ℕ} (hq : 0 < q) (hpq : q < p) {a : K}
    (z : ℕ → K) (z0 : z 0 = a) (step : ∀ i, (z (i+1)-a)^q = z i^p)
    {s n : ℕ} (hn : 0 < n) (periodic : ∀ i, s ≤ i → z (i+n) = z i) :
    ∃ L : IntermediateField ℚ K, NumberField L ∧ ∃ x : ℕ → L, ∀ i, (x i : K) = z i := by
  let L := IntermediateField.adjoin ℚ (Set.range z)
  have zint (i : ℕ) : IsIntegral ℤ (z i) :=
    isIntegral hq hpq z z0 step (show s < s+n by omega) (periodic s le_rfl).symm i
  let : Finite (Set.range z) := (finite_range z hn periodic).to_subtype
  let : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨i,rfl⟩; exact (zint i).tower_top)
  exact ⟨L, NumberField.of_module_finite ℚ L,
    fun i => ⟨z i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩, fun _ => rfl⟩

#print axioms numberFieldModel
#print axioms isIntegral
end Transversality.OrbitIntegral
