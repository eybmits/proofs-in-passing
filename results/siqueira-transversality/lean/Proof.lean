module

public import GermExistence
public import ThreeBranches

@[expose] public section

/-! # Siqueira's transversality conjecture

`IsMisiurewicz` contains only the original dynamical conditions. The first
main theorem constructs the analytic closing relation at any such parameter.
The second asserts the same simple zero for *every* valid marking of the
orbit at its first cycle entry. The final theorem gives an explicit interval
containing a three-branch example of critical-value preperiod three.
-/
namespace Transversality
open QuadraticDynamics Portrait GermExistence

/-- Exactly one bounded forward orbit starts from zero, and this orbit is
strictly preperiodic. The polynomial relation is `(w-a)^q = z^p`. -/
def IsMisiurewicz (p q : ℕ) (a : ℂ) : Prop := ∃ w, MisiurewiczOrbit p q a w

/-- Any marked first entry does give a strictly preperiodic orbit in the
original dynamical sense. -/
theorem parameter_of_marked {p q A n : ℕ} {a : ℂ} {Z : ℕ → ℂ → ℂ}
    (P : Marked p q a Z A n) : IsMisiurewicz p q a := by
  let w := prepend 0 (fun j => Z j a)
  refine ⟨w, P.unique, ⟨n,P.period_pos,A+2,?_⟩, ?_⟩
  · intro j hj
    obtain _|j := j
    · omega
    · rw [show j+1+n = (j+n)+1 by omega]
      change Z (j+n) a = Z j a
      exact P.periodic j (by omega)
  · rintro ⟨t,ht,per⟩
    have hp (k : ℕ) : Z (k+t) a = Z k a := by
      have h := per (k+1)
      rw [show k+1+t = k+t+1 by omega] at h
      exact h
    apply P.first_entry
    calc Z A a = Z (A+t) a := (hp A).symm
         _ = Z (A+t+n) a := (P.periodic _ (by omega)).symm
         _ = Z (A+n) a := by simpa only [show A+n+t = A+t+n by omega] using hp (A+n)

/-- At every Misiurewicz parameter the analytic critical relation exists and
has a simple zero: its value is zero and its complex derivative is nonzero. -/
theorem simple_critical_relation {p q : ℕ} (hq : 2 ≤ q) (hpq : q < p) {a : ℂ}
    (ha : IsMisiurewicz p q a) : ∃ (A n : ℕ) (Z : ℕ → ℂ → ℂ),
    Marked p q a Z A n ∧ (∀ j, AnalyticAt ℂ (Z j) a) ∧
      Z (A+1+n) a - Z (A+1) a = 0 ∧
      deriv (fun c => Z (A+1+n) c - Z (A+1) c) a ≠ 0 := by
  obtain ⟨w,hw⟩ := ha
  obtain ⟨A,n,Z,hZ,_,han,hd⟩ := dynamical_transversality hq hpq hw
  exact ⟨A,n,Z,hZ,han,sub_eq_zero.mpr (hZ.periodic _ le_rfl),hd⟩

/-- Every analytic marking has the same transversality conclusion. -/
theorem every_marked_critical_relation {p q A n : ℕ} (hq : 2 ≤ q) (hpq : q < p)
    {a : ℂ} {Z : ℕ → ℂ → ℂ} (P : Marked p q a Z A n) :
    Z (A+1+n) a - Z (A+1) a = 0 ∧
    deriv (fun c => Z (A+1+n) c - Z (A+1) c) a ≠ 0 :=
  ⟨sub_eq_zero.mpr (P.periodic _ le_rfl),siqueira_transversality hq hpq P⟩

/-- A real parameter in the indicated interval realizes the three-branch
example with period one and critical-value preperiod three. -/
theorem three_branch_parameter : ∃ a : ℝ, -(19/10) < a ∧ a < -(189/100) ∧
    IsMisiurewicz 6 3 (a : ℂ) ∧
    Marked 6 3 (a : ℂ) (QuadraticExpansion.orbit (fun _ => 1)) 2 1 := by
  obtain ⟨a,hl,hr,P⟩ := ThreeBranches.three_branch_witness
  exact ⟨a,hl,hr,parameter_of_marked P,P⟩

#print axioms simple_critical_relation
#print axioms every_marked_critical_relation
#print axioms three_branch_parameter
end Transversality
