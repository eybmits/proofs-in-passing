module

public import SmallOdd
public import LargeOrder

@[expose] public section

/-! Assemble the bounds on branch counts, retaining only an actual first
collision and uniqueness of the bounded critical orbit. -/
namespace QuadraticSmall
open QuadraticCorrespondences.Arithmetic QuadraticDynamics QuadraticTrapping

/-- At any collision of two distinct incoming quadratic sites the two
coordinates are automatically nonzero. -/
theorem incoming_nonzero {q : ℕ} (hq : 0 < q) (u : ℕ → ℂ) (labels : ∀ l, u l^q = 1)
    (a : ℂ) {i j : ℕ} (hclosed : orbit u a (i+1) = orbit u a (j+1))
    (hxy : orbit u a i ≠ orbit u a j) : orbit u a i ≠ 0 ∧ orbit u a j ≠ 0 := by
  have hn (l : ℕ) : u l ≠ 0 := fun h => by simpa [h,zero_pow hq.ne'] using labels l
  have hc : u i*(orbit u a i)^2 = u j*(orbit u a j)^2 := add_left_cancel hclosed
  constructor
  · intro hx
    rw [hx,zero_pow (by decide : 2 ≠ 0),mul_zero] at hc
    exact hxy (hx.trans (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc.symm).resolve_left (hn j))).symm)
  · intro hy
    rw [hy,zero_pow (by decide : 2 ≠ 0),mul_zero] at hc
    exact hxy ((eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc).resolve_left (hn i))).trans hy.symm)

/-- For every positive multiple of four there are two finite arithmetic cases
below the angular threshold; all remaining orders use the invariant annulus. -/
theorem four_dvd_transversality {q : ℕ} (hq : 0 < q) (hfour : 4 ∣ q)
    (u : ℕ → ℂ) (labels : ∀ l, u l^q = 1) (a : ℂ) {i j : ℕ} (hij : i < j)
    (hclosed : orbit u a (i+1) = orbit u a (j+1)) (hxy : orbit u a i ≠ orbit u a j)
    (hu : UniqueBoundedOrbit (Step q a) 0 (criticalOrbit u a)) :
    deriv (fun c => orbit u c (j+1) - orbit u c (i+1)) a ≠ 0 := by
  obtain ⟨hxi,hyj⟩ := incoming_nonzero hq u labels a hclosed hxy
  by_cases large : 12 ≤ q
  · have ha : a ≠ 0 := by
      intro hz
      have allzero (l : ℕ) : orbit u a l = 0 := by
        induction l with
        | zero => exact hz
        | succ l ih => rw [orbit,ih,hz]; norm_num
      exact hxi (allzero i)
    have h := large_order_transversality large u a ha labels hu (i+1) (j-i) (by omega)
    simpa only [show i+1+(j-i) = j+1 by omega,analytic_orbit_eq] using h
  · obtain ⟨k,hk⟩ := hfour
    have hc : q = 4 ∨ q = 8 := by omega
    rcases hc with rfl | rfl
    · exact two_power_transversality 2 u labels a hij hclosed hxy hxi hyj
    · exact two_power_transversality 3 u labels a hij hclosed hxy hxi hyj

/-- Every first collision of distinct points on the unique bounded marked
critical orbit has nonzero complex closing derivative, for every branch count. -/
theorem quadratic_fixed_word {q : ℕ} (hq : 0 < q)
    (u : ℕ → ℂ) (labels : ∀ l, u l^q = 1) (a : ℂ) {i j : ℕ} (hij : i < j)
    (hclosed : orbit u a (i+1) = orbit u a (j+1)) (hxy : orbit u a i ≠ orbit u a j)
    (hu : UniqueBoundedOrbit (Step q a) 0 (criticalOrbit u a)) :
    deriv (fun c => orbit u c (j+1) - orbit u c (i+1)) a ≠ 0 := by
  by_cases hfour : 4 ∣ q
  · exact four_dvd_transversality hq hfour u labels a hij hclosed hxy hu
  · obtain ⟨hxi,hyj⟩ := incoming_nonzero hq u labels a hclosed hxy
    rw [deriv_closing_eq]
    exact sub_ne_zero.mpr (Ne.symm (quadratic_branch_count_indivisible_by_four
      hq hfour u labels a hij hclosed hxy hxi hyj))

#print axioms incoming_nonzero
#print axioms four_dvd_transversality
#print axioms quadratic_fixed_word
end QuadraticSmall
