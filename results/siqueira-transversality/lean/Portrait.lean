module

public import BoundedOrbit
public import Branch

@[expose] public section

/-! Marked analytic branches and the relation between strict preperiodicity,
minimal cycle entry, and the absence of further visits to the critical point. -/
namespace Transversality.Portrait
open Filter QuadraticDynamics
open scoped Topology

/-- `Z j` is the analytic continuation of the `j`th site as a function of the
parameter. The finite preperiod is `A+1`, and the positive period is `n`.
The last hypothesis says that the predecessor has not yet joined the cycle. -/
structure Marked (p q : ℕ) (a : ℂ) (Z : ℕ → ℂ → ℂ) (A n : ℕ) : Prop where
  start : Z 0 = id
  differentiable : ∀ j, DifferentiableAt ℂ (Z j) a
  branch : ∀ j, ∀ᶠ c in 𝓝 a, (Z (j+1) c-c)^q = Z j c^p
  unique : UniqueBoundedOrbit (fun x y : ℂ => (y-a)^q = x^p) 0 (prepend 0 (fun j => Z j a))
  period_pos : 0 < n
  periodic : ∀ j, A+1 ≤ j → Z (j+n) a = Z j a
  first_entry : Z A a ≠ Z (A+n) a

/-- A return to zero would make the critical orbit periodic from the start.
This contradicts the first entry into the marked cycle. -/
theorem sites_nonzero {p q A n : ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ}
    (P : Marked p q a Z A n) (i : ℕ) : Z i a ≠ 0 := by
  intro hzero
  let w := prepend 0 (fun j => Z j a)
  have hu : UniqueBoundedOrbit (fun x y : ℂ => (y-a)^q = x^p) 0 w := P.unique
  obtain ⟨B,hB⟩ := hu.1.bound
  have hw : BoundedOrbit (fun x y : ℂ => (y-a)^q = x^p) 0 (fun k => w (i+1+k)) := by
    refine ⟨?_, fun k => hu.1.step (i+1+k), B, fun k => hB _⟩
    exact hzero
  have hp (k : ℕ) : Z (i+1+k) a = Z k a := congrFun (hu.2 _ hw) (k+1)
  apply P.first_entry
  calc Z A a = Z (i+1+A) a := (hp A).symm
       _ = Z (i+1+A+n) a := (P.periodic _ (by omega)).symm
       _ = Z (A+n) a := by simpa only [Nat.add_assoc] using hp (A+n)

/-- Read the marked quadratic coefficient from a nonzero orbit site. -/
noncomputable def phase (a : ℂ) (Z : ℕ → ℂ → ℂ) (j : ℕ) :=
  (Z (j+1) a - a)/(Z j a)^2

theorem phase_pow {q A n : ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ}
    (P : Marked (2*q) q a Z A n) (j : ℕ) : (phase a Z j)^q = 1 := by
  unfold phase
  rw [div_pow, (P.branch j).self_of_nhds, pow_mul, div_self]
  exact pow_ne_zero _ (pow_ne_zero _ (sites_nonzero P j))

theorem phase_orbit {q A n : ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ}
    (P : Marked (2*q) q a Z A n) (j : ℕ) : QuadraticExpansion.orbit (phase a Z) j a = Z j a := by
  induction j with
  | zero => simp [P.start, QuadraticExpansion.orbit]
  | succ j ih =>
    simp only [QuadraticExpansion.orbit, ih, phase]
    field_simp [sites_nonzero P j]
    ring

theorem phase_velocity {q A n : ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ}
    (hq : 0 < q) (P : Marked (2*q) q a Z A n) (j : ℕ) :
    QuadraticExpansion.velocity (phase a Z) a j = deriv (Z j) a := by
  induction j with
  | zero => simp [P.start, QuadraticExpansion.velocity]
  | succ j ih =>
    have he := Branch.velocity (p := 2*q) (by omega) hq
      (P.differentiable j).hasDerivAt (P.differentiable (j+1)).hasDerivAt
      (P.branch j) (sites_nonzero P j)
    rw [QuadraticExpansion.velocity,phase_orbit P,ih,he]
    unfold phase
    push_cast
    field_simp [sites_nonzero P j, (show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne')]

#print axioms sites_nonzero
#print axioms phase_orbit
#print axioms phase_velocity
end Transversality.Portrait
