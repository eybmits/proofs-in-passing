module

public import Expansion

@[expose] public section

/-! Bounded paths in a complex relation. An invariant bounded set supplies an
infinite continuation; uniqueness forces each such continuation to coincide
with the marked orbit after their common finite prefix. -/

namespace QuadraticDynamics

structure BoundedOrbit (R : ℂ → ℂ → Prop) (a : ℂ) (z : ℕ → ℂ) : Prop where
  start : z 0 = a
  step : ∀ j, R (z j) (z (j+1))
  bound : ∃ B : ℝ, ∀ j, ‖z j‖ ≤ B

def UniqueBoundedOrbit (R : ℂ → ℂ → Prop) (a : ℂ) (z : ℕ → ℂ) : Prop :=
  BoundedOrbit R a z ∧ ∀ w, BoundedOrbit R a w → w = z

/-- Iterating a choice of viable successor while retaining membership at every step. -/
theorem viable_path {R : ℂ → ℂ → Prop} {S : ℂ → Prop}
    (hstep : ∀ x, S x → ∃ y, R x y ∧ S y) {y : ℂ} (hy : S y) :
    ∃ p : ℕ → ℂ, p 0 = y ∧ (∀ j, R (p j) (p (j+1))) ∧ ∀ j, S (p j) := by
  let next (x : {x // S x}) : {x // S x} :=
    ⟨(hstep x x.property).choose, (hstep x x.property).choose_spec.2⟩
  let p : ℕ → {x // S x} := Nat.rec ⟨y,hy⟩ (fun _ x => next x)
  exact ⟨fun j => (p j).val, rfl, fun j => (hstep _ (p j).property).choose_spec.1,
    fun j => (p j).property⟩

/-- Splice a bounded continuation after a finite prefix. -/
theorem forced_successor {R : ℂ → ℂ → Prop} {a : ℂ} {z : ℕ → ℂ}
    (hu : UniqueBoundedOrbit R a z) (k : ℕ) {y : ℂ} (hxy : R (z k) y)
    {S : ℂ → Prop} (hy : S y) (hstep : ∀ x, S x → ∃ t, R x t ∧ S t)
    (hbound : ∃ B : ℝ, ∀ x, S x → ‖x‖ ≤ B) :
    y = z (k+1) := by
  obtain ⟨p,hp₀,hpstep,hpS⟩ := viable_path hstep hy
  let w (n : ℕ) := if n ≤ k then z n else p (n-(k+1))
  have hw : BoundedOrbit R a w := by
    constructor
    · simpa [w] using hu.1.start
    · intro n
      by_cases hlt : n < k
      · simpa [w, Nat.le_of_lt hlt, Nat.succ_le_of_lt hlt] using hu.1.step n
      · by_cases heq : n = k
        · subst n
          simpa [w,hp₀] using hxy
        · have hn : ¬ n ≤ k := by omega
          have hn' : ¬ n+1 ≤ k := by omega
          simp only [w, ite_eq_right hn, ite_eq_right hn']
          rw [show n+1-(k+1) = n-(k+1)+1 by omega]
          exact hpstep _
    · obtain ⟨B,hB⟩ := hu.1.bound
      obtain ⟨C,hC⟩ := hbound
      refine ⟨max B C, fun j => ?_⟩
      by_cases hj : j ≤ k
      · simpa only [w,ite_eq_left hj] using (hB j).trans (le_max_left B C)
      · simpa only [w,ite_eq_right hj] using (hC _ (hpS _)).trans (le_max_right B C)
  have heq := congrFun (hu.2 w hw) (k+1)
  simpa [w,hp₀] using heq

/-- Adjoin a starting point to a forward orbit. -/
def prepend (x : ℂ) (p : ℕ → ℂ) : ℕ → ℂ
  | 0 => x
  | j+1 => p j

/-- The unique bounded continuation property passes to the tail. -/
theorem unique_tail {R : ℂ → ℂ → Prop} {a : ℂ} {z : ℕ → ℂ}
    (hu : UniqueBoundedOrbit R a z) :
    UniqueBoundedOrbit R (z 1) (fun j => z (j+1)) := by
  obtain ⟨B,hB⟩ := hu.1.bound
  refine ⟨⟨rfl, fun j => hu.1.step (j+1), B, fun j => hB (j+1)⟩, ?_⟩
  intro w hw
  have hw' : BoundedOrbit R a (prepend a w) := by
    constructor
    · rfl
    · intro j
      cases j with
      | zero => simpa [prepend,hw.start,hu.1.start] using hu.1.step 0
      | succ j => exact hw.step j
    · obtain ⟨C,hC⟩ := hw.bound
      refine ⟨max ‖a‖ C, fun j => ?_⟩
      cases j with
      | zero => exact le_max_left _ _
      | succ j => exact (hC j).trans (le_max_right _ _)
  exact funext fun j => congrFun (hu.2 _ hw') (j+1)

end QuadraticDynamics

#print axioms QuadraticDynamics.forced_successor
