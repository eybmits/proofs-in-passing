module

public import Portrait
public import Analytic
public import QuadraticCases

@[expose] public section

/-! Transversality for marked holomorphic branches of the power correspondence.
`Marked` records a unique bounded critical orbit and its first entry into a
cycle. The closing difference is the difference of two complex functions of
the parameter. -/
namespace Transversality
open Portrait QuadraticDynamics QuadraticExpansion

private theorem closing_derivative_agrees {q A n : ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ}
    (hq : 0 < q) (P : Marked (2*q) q a Z A n) (i j : ℕ) :
    deriv (fun c => Z j c - Z i c) a =
      deriv (fun c => orbit (phase a Z) j c - orbit (phase a Z) i c) a := by
  rw [((P.differentiable j).hasDerivAt.fun_sub (P.differentiable i).hasDerivAt).deriv,
    ((hasDerivAt_orbit _ a j).fun_sub (hasDerivAt_orbit _ a i)).deriv,
    phase_velocity hq P j, phase_velocity hq P i]

private theorem bounded_phase_orbit {q A n : ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ}
    (P : Marked (2*q) q a Z A n) :
    UniqueBoundedOrbit (QuadraticTrapping.Step q a) 0 (criticalOrbit (phase a Z) a) := by
  have heq : criticalOrbit (phase a Z) a = prepend 0 (fun j => Z j a) := by
    funext j
    cases j with
    | zero => rfl
    | succ j => exact phase_orbit P j
  rw [heq]
  exact P.unique

/-- The quadratic geometric part applies to any analytic selection of the
branches, with its velocities inferred by differentiating the power relation. -/
theorem large_marked {q A n : ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ} (hq : 12 ≤ q)
    (P : Marked (2*q) q a Z A n) :
    deriv (fun c => Z (A+1+n) c - Z (A+1) c) a ≠ 0 := by
  rw [closing_derivative_agrees (by omega) P]
  have ha := sites_nonzero P 0
  simp only [P.start, id_eq] at ha
  exact large_order_transversality hq _ a ha (phase_pow P) (bounded_phase_orbit P) _ _ P.period_pos

/-- Mandap's reduced-numerator range, certified for an actual marked orbit. -/
theorem nonquadratic_marked {p q A n : ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ}
    (hq : 0 < q) (hpq : q < p) (hneq : p ≠ 2*q) (P : Marked p q a Z A n) :
    deriv (fun c => Z (A+1+n) c - Z (A+1) c) a ≠ 0 := by
  simpa only [show A+1+n = A+n+1 by omega] using
    Analytic.nonquadratic_transversality hq hpq P.period_pos hneq a Z P.start P.differentiable
      P.branch (sites_nonzero P) P.periodic P.first_entry

/-- Siqueira's transversality conjecture at every Misiurewicz parameter of
`(w-c)^q = z^p`. Here `A+1` is the first cycle entry, `n` its period,
and `Z` is any analytic marking of the unique bounded critical orbit. -/
theorem siqueira_transversality {p q A n : ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ}
    (hq : 2 ≤ q) (hpq : q < p) (P : Marked p q a Z A n) :
    deriv (fun c => Z (A+1+n) c - Z (A+1) c) a ≠ 0 := by
  have hq' : 0 < q := by omega
  by_cases he : p = 2*q
  · subst p
    let u := phase a Z
    have horb (j : ℕ) : QuadraticCorrespondences.Arithmetic.orbit u a j = Z j a :=
      (QuadraticSmall.analytic_orbit_eq u a j).symm.trans (phase_orbit P j)
    have heq : A+n+1 = A+1+n := by omega
    have hclosed : QuadraticCorrespondences.Arithmetic.orbit u a (A+1) =
        QuadraticCorrespondences.Arithmetic.orbit u a (A+n+1) := by
      rw [horb,horb,heq,P.periodic _ le_rfl]
    have hdistinct : QuadraticCorrespondences.Arithmetic.orbit u a A ≠
        QuadraticCorrespondences.Arithmetic.orbit u a (A+n) := by
      simpa only [horb] using P.first_entry
    have h := QuadraticSmall.quadratic_fixed_word hq' u (phase_pow P) a
      (Nat.lt_add_of_pos_right P.period_pos) hclosed hdistinct (bounded_phase_orbit P)
    rw [closing_derivative_agrees hq' P]
    simpa only [QuadraticSmall.analytic_orbit_eq,heq,u] using h
  · exact nonquadratic_marked hq' hpq he P

#print axioms siqueira_transversality
#print axioms large_marked
#print axioms nonquadratic_marked
end Transversality
