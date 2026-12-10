module

public import Conjecture
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! Construction of an analytic marking from Siqueira's dynamical definition.
The critical orbit is indexed from its starting point zero. Each step uses the
branch of the complex power near the normalized input one. -/

noncomputable section
namespace Transversality.GermExistence
open QuadraticDynamics Portrait
open Filter
open scoped Topology

/-- Local parameter branches through a prescribed sequence of critical values.
Their global representatives need only be analytic near the marked parameter. -/
def continuation (p q : ℕ) (a : ℂ) (z : ℕ → ℂ) : ℕ → ℂ → ℂ
  | 0, c => c
  | i+1, c => c + (z (i+1)-a) * ((continuation p q a z i c)/(z i))^((p:ℂ)/q)

theorem continuation_value (p q : ℕ) (a : ℂ) (z : ℕ → ℂ)
    (hstart : z 0 = a) (hnz : ∀ i, z i ≠ 0) (i : ℕ) :
    continuation p q a z i a = z i := by
  induction i with
  | zero => exact hstart.symm
  | succ i ih => simp [continuation,ih,hnz]

private theorem analytic_cpow_at_one (r : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => t^r) 1 := by
  apply DifferentiableOn.analyticAt (s := Complex.slitPlane) _
    (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  exact fun z hz => (differentiableAt_id.cpow_const hz).differentiableWithinAt

theorem continuation_analytic (p q : ℕ) (a : ℂ) (z : ℕ → ℂ)
    (hstart : z 0 = a) (hnz : ∀ i, z i ≠ 0) (i : ℕ) :
    AnalyticAt ℂ (continuation p q a z i) a := by
  induction i with
  | zero => exact analyticAt_id
  | succ i ih =>
    let f (c : ℂ) := continuation p q a z i c / z i
    have hf : AnalyticAt ℂ f a := ih.div analyticAt_const (hnz i)
    have hfa : f a = 1 := by simp [f,continuation_value p q a z hstart hnz,hnz]
    have hg : AnalyticAt ℂ (fun t : ℂ => t^((p:ℂ)/q)) (f a) := hfa ▸ analytic_cpow_at_one _
    exact analyticAt_id.add (analyticAt_const.mul (hg.comp hf))

theorem continuation_step {p q : ℕ} (hq : 0 < q) (a : ℂ) (z : ℕ → ℂ)
    (hstep : ∀ i, (z (i+1)-a)^q = z i^p) (hnz : ∀ i, z i ≠ 0) (i : ℕ) (c : ℂ) :
    (continuation p q a z (i+1) c-c)^q = (continuation p q a z i c)^p := by
  have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [continuation,add_sub_cancel_left,mul_pow,← Complex.cpow_mul_nat,
    div_mul_cancel₀ _ hqc,Complex.cpow_natCast,hstep,div_pow]
  field_simp [hnz i]

/-- Every nonzero forward relation orbit based at the critical value has an
analytic parameter marking, independently of boundedness or periodicity. -/
theorem exists_analytic_marking {p q : ℕ} (hq : 0 < q) (a : ℂ) (z : ℕ → ℂ)
    (hstart : z 0 = a) (hnz : ∀ i, z i ≠ 0)
    (hstep : ∀ i, (z (i+1)-a)^q = z i^p) :
    ∃ Z : ℕ → ℂ → ℂ, Z 0 = id ∧ (∀ i, Z i a = z i) ∧ (∀ i, AnalyticAt ℂ (Z i) a) ∧
      ∀ i c, (Z (i+1) c-c)^q = (Z i c)^p :=
  ⟨continuation p q a z,rfl,continuation_value p q a z hstart hnz,
    continuation_analytic p q a z hstart hnz,continuation_step hq a z hstep hnz⟩

/-- A forward orbit of zero is strictly preperiodic if a positive shift agrees
on a tail and no positive shift agrees everywhere. -/
structure MisiurewiczOrbit (p q : ℕ) (a : ℂ) (w : ℕ → ℂ) : Prop where
  unique : UniqueBoundedOrbit (fun x y : ℂ => (y-a)^q = x^p) 0 w
  eventuallyPeriodic : ∃ n : ℕ, 0 < n ∧ ∃ b : ℕ, ∀ j, b ≤ j → w (j+n) = w j
  strictlyPreperiodic : ¬ ∃ n : ℕ, 0 < n ∧ ∀ j, w (j+n) = w j

/-- Uniqueness turns a second visit to zero into a period of the whole orbit. -/
theorem no_critical_return {p q : ℕ} {a : ℂ} {w : ℕ → ℂ} (P : MisiurewiczOrbit p q a w)
    {i : ℕ} (hi : 0 < i) : w i ≠ 0 := by
  intro hz
  obtain ⟨B,hB⟩ := P.unique.1.bound
  have ht : BoundedOrbit (fun x y : ℂ => (y-a)^q=x^p) 0 (fun j => w (i+j)) :=
    ⟨by simpa using hz, fun j => P.unique.1.step (i+j), B, fun j => hB (i+j)⟩
  apply P.strictlyPreperiodic
  refine ⟨i,hi,fun j => ?_⟩
  simpa only [Nat.add_comm j i] using congrFun (P.unique.2 _ ht) j

/-- From the unique bounded strictly preperiodic orbit of zero alone, obtain
an analytic marking with the correct values and transverse closing function.
The period and first-entry index are selected by minimization. -/
theorem dynamical_transversality_exact {p q : ℕ} (hq : 2 ≤ q) (hpq : q < p) {a : ℂ}
    {w : ℕ → ℂ} (P : MisiurewiczOrbit p q a w) :
    ∃ (A n : ℕ) (Z : ℕ → ℂ → ℂ), Marked p q a Z A n ∧
      (∀ j, Z j a = w (j+1)) ∧ (∀ j, AnalyticAt ℂ (Z j) a) ∧
      deriv (fun c => Z (A+1+n) c - Z (A+1) c) a ≠ 0 ∧
      (∀ r : ℕ, 0 < r → (∃ b : ℕ, ∀ j, b ≤ j → w (j+r) = w j) → n ≤ r) ∧
      (∀ b : ℕ, (∀ j, b ≤ j → w (j+n) = w j) → A+2 ≤ b) ∧
      (∀ b : ℕ, (∀ j, b ≤ j → w (j+n+1) = w (j+1)) → A+1 ≤ b) := by
  classical
  let n := Nat.find P.eventuallyPeriodic
  have hn : 0 < n := (Nat.find_spec P.eventuallyPeriodic).1
  have hb : ∃ b : ℕ, ∀ j, b ≤ j → w (j+n) = w j := (Nat.find_spec P.eventuallyPeriodic).2
  let b := Nat.find hb
  have hper : ∀ j, b ≤ j → w (j+n) = w j := Nat.find_spec hb
  have hz0 : w 0 = 0 := P.unique.1.start
  have hz1 : w 1 = a := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := q)
    simpa [hz0,zero_pow (show p ≠ 0 by omega)] using P.unique.1.step 0
  have hb2 : 2 ≤ b := by
    by_contra! hsmall
    have h := hper 1 (by omega)
    rw [hz1,Nat.add_comm 1 n] at h
    have hr := P.unique.1.step n
    change (w (n+1)-a)^q = w n^p at hr
    rw [h,sub_self,zero_pow (by omega : q ≠ 0)] at hr
    exact no_critical_return P hn (eq_zero_of_pow_eq_zero hr.symm)
  let A := b-2
  have hbA : b = A+2 := by dsimp [A]; omega
  have hdist : w (A+1) ≠ w (A+n+1) := by
    intro he
    have hx : ∀ j, A+1 ≤ j → w (j+n) = w j := by
      intro j hj
      rcases eq_or_lt_of_le hj with hj | hj
      · subst j; simpa only [Nat.add_right_comm A 1 n] using he.symm
      · exact hper j (by omega)
    have := Nat.find_min' hb hx
    change b ≤ A+1 at this
    omega
  let z (j : ℕ) := w (j+1)
  let Z := continuation p q a z
  have zstart : z 0 = a := hz1
  have znz (j : ℕ) : z j ≠ 0 := no_critical_return P (Nat.succ_pos j)
  have v (j : ℕ) : Z j a = z j := continuation_value p q a z zstart znz j
  have an (j : ℕ) : AnalyticAt ℂ (Z j) a := continuation_analytic p q a z zstart znz j
  have zr (j : ℕ) : (z (j+1)-a)^q = z j^p := P.unique.1.step (j+1)
  have e : prepend 0 (fun j => Z j a) = w := by
    funext j
    cases j with
    | zero => exact hz0.symm
    | succ j => exact v j
  have marked : Marked p q a Z A n := by
    refine ⟨rfl, fun j => (an j).differentiableAt, ?_, e ▸ P.unique, hn, ?_, ?_⟩
    · exact fun j => Filter.Eventually.of_forall (continuation_step (by omega) a z zr znz j)
    · intro j hj
      simp only [v,z]
      simpa only [Nat.add_right_comm j 1 n] using hper (j+1) (by omega)
    · simpa only [v,z] using hdist
  have leastEntry (t : ℕ) (ht : ∀ j, t ≤ j → w (j+n) = w j) : A+2 ≤ t :=
    hbA ▸ Nat.find_min' hb (m := t) ht
  refine ⟨A,n,Z,marked,v,an,siqueira_transversality hq hpq marked,
    fun r hr htail => Nat.find_min' P.eventuallyPeriodic (show 0 < r ∧ _ from ⟨hr,htail⟩),
    leastEntry,fun t ht => ?_⟩
  have tail : ∀ j, t+1 ≤ j → w (j+n) = w j := by
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    simpa only [Nat.add_right_comm k 1 n] using ht k (by omega)
  have := leastEntry (t+1) tail
  omega

/-- The marked closing function at a purely dynamical Misiurewicz orbit has
a nonzero analytic parameter derivative. -/
theorem dynamical_transversality {p q : ℕ} (hq : 2 ≤ q) (hpq : q < p) {a : ℂ}
    {w : ℕ → ℂ} (P : MisiurewiczOrbit p q a w) :
    ∃ (A n : ℕ) (Z : ℕ → ℂ → ℂ), Marked p q a Z A n ∧
      (∀ j, Z j a = w (j+1)) ∧ (∀ j, AnalyticAt ℂ (Z j) a) ∧
      deriv (fun c => Z (A+1+n) c - Z (A+1) c) a ≠ 0 := by
  obtain ⟨A,n,Z,marked,hvalue,hanalytic,ht,_⟩ := dynamical_transversality_exact hq hpq P
  exact ⟨A,n,Z,marked,hvalue,hanalytic,ht⟩

end Transversality.GermExistence

#print axioms Transversality.GermExistence.continuation_analytic
#print axioms Transversality.GermExistence.exists_analytic_marking
#print axioms Transversality.GermExistence.dynamical_transversality_exact
#print axioms Transversality.GermExistence.dynamical_transversality
