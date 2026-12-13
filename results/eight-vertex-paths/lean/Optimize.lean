import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
Numerical review for the eight-vertex path problem.

All quantities are integers. The graph order is n, the number of vertices outside
the four anchors is n - 4, and a of those vertices are shared neighbors. A comparison
between two densities is stated after cross multiplication by positive denominators.
This file concerns only the numerical part of the proof. The main result is
numerical_maximum, and the inputs from the combinatorial reductions are spelled
out in accepts and Secondary. The numerical objective is connected for a single
component and envelope for arbitrary lists of components. The integer functions
are evaluated only on the indicated ranges.
-/

namespace PathEight

def triple (a : ℤ) := a * (a - 1) * (a - 2)

def score (n a : ℤ) := 6 * (n - 4 - a) * triple a

def chosen (n : ℤ) := (3 * (n - 4) + 3) / 4

def F (n : ℤ) := score n (chosen n)

def H (n : ℤ) := 24 * triple (n - 5)

def admissible (n a : ℤ) := 1 ≤ a ∧ a ≤ n - 5

def maximizes (n a : ℤ) := ∀ x : ℤ, admissible n x → score n x ≤ score n a

theorem difference (n a : ℤ) :
    score n (a + 1) - score n a =
      6 * a * (a - 1) * (3 * (n - 4) - 4 * a - 1) := by
  unfold score triple
  ring

theorem triple_pos {a : ℤ} (ha : 3 ≤ a) : 0 < triple a := by
  have ha₁ : 0 < a - 1 := by omega
  have ha₂ : 0 < a - 2 := by omega
  unfold triple
  positivity

theorem score_pos {n a : ℤ} (ha : 3 ≤ a) (hb : a ≤ n - 5) : 0 < score n a := by
  have h : 0 < n - 4 - a := by omega
  exact mul_pos (mul_pos (by decide) h) (triple_pos ha)

/-- All maxima, including the two adjacent choices in the tie case. -/
theorem maximizes_iff {n a : ℤ} (hn : 8 ≤ n) (ha : admissible n a) :
    maximizes n a ↔ 3 * (n - 4) - 1 ≤ 4 * a ∧ 4 * a ≤ 3 * (n - 4) + 3 := by
  unfold admissible at ha
  constructor
  · intro hm
    have ha₃ : 3 ≤ a := by
      have hp := (score_pos (n := n) (a := 3) (by decide) (by omega)).trans_le
        (hm 3 (by unfold admissible; omega))
      by_contra hb
      have : a = 1 ∨ a = 2 := by omega
      rcases this with h | h <;> subst a <;> simp [score, triple] at hp
    constructor
    · by_contra h
      have hx := hm (a + 1) (by unfold admissible; omega)
      apply (not_lt_of_ge hx)
      apply lt_of_sub_pos
      rw [difference]
      have h₁ : 0 < a - 1 := by omega
      have h₂ : 0 < 3 * (n - 4) - 4 * a - 1 := by omega
      positivity
    · by_contra h
      have hx := hm (a - 1) (by unfold admissible; omega)
      have hd := difference n (a - 1)
      rw [sub_add_cancel] at hd
      have h₁ : 0 < a - 1 := by omega
      have h₂ : 0 < a - 1 - 1 := by omega
      have h₃ : 3 * (n - 4) - 4 * (a - 1) - 1 < 0 := by omega
      have hneg := mul_neg_of_pos_of_neg (show 0 < 6 * (a - 1) * (a - 1 - 1) by
        positivity) h₃
      omega
  · intro hs x
    refine Int.inductionOn' (motive := fun y => admissible n y → score n y ≤ score n a)
      x a ?_ ?_ ?_
    · intro _
      exact le_rfl
    · intro k hk ih hx
      unfold admissible at hx
      refine le_trans ?_ (ih (by unfold admissible; omega))
      have hd := difference n k
      have h₁ : 0 ≤ k := by omega
      have h₂ : 0 ≤ k - 1 := by omega
      have h₃ : 3 * (n - 4) - 4 * k - 1 ≤ 0 := by omega
      have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 6 * k * (k - 1) by
        positivity) h₃
      omega
    · intro k hk ih hx
      unfold admissible at hx
      refine le_trans ?_ (ih (by unfold admissible; omega))
      apply le_of_sub_nonneg
      have hd := difference n (k - 1)
      rw [sub_add_cancel] at hd
      rw [hd]
      have h₁ : 0 ≤ k - 1 := by omega
      have h₂ : 0 ≤ k - 1 - 1 := by omega
      have h₃ : 0 ≤ 3 * (n - 4) - 4 * (k - 1) - 1 := by omega
      positivity

theorem chosen_bounds {n : ℤ} (hn : 8 ≤ n) :
    3 ≤ chosen n ∧ chosen n ≤ n - 5 ∧
    3 * (n - 4) ≤ 4 * chosen n ∧ 4 * chosen n ≤ 3 * (n - 4) + 3 := by
  unfold chosen
  omega

theorem chosen_maximizes {n : ℤ} (hn : 8 ≤ n) : maximizes n (chosen n) := by
  have h := chosen_bounds hn
  exact (maximizes_iff hn (by unfold admissible; omega)).mpr (by omega)

theorem score_le_F {n a : ℤ} (hn : 8 ≤ n) (ha : admissible n a) : score n a ≤ F n :=
  chosen_maximizes hn a ha

theorem score_eq_F_iff {n a : ℤ} (hn : 8 ≤ n) (ha : admissible n a) :
    score n a = F n ↔ 3 * (n - 4) - 1 ≤ 4 * a ∧ 4 * a ≤ 3 * (n - 4) + 3 := by
  rw [← maximizes_iff hn ha]
  constructor
  · intro h x hx
    rw [h]
    exact score_le_F hn hx
  · intro hm
    have h := chosen_bounds hn
    exact le_antisymm (score_le_F hn ha) (hm (chosen n) (by unfold admissible; omega))

theorem F_pos {n : ℤ} (hn : 8 ≤ n) : 0 < F n :=
  score_pos (chosen_bounds hn).1 (chosen_bounds hn).2.1

/-- Reusing the maximizing a and adding q private leaves gives a valid competitor. -/
theorem add_leaves {n q : ℤ} (hn : 8 ≤ n) (hq : 0 ≤ q) :
    F n + 6 * q * triple (chosen n) ≤ F (n + q) := by
  have ha := chosen_bounds hn
  calc
    _ = score (n + q) (chosen n) := by unfold F score; ring
    _ ≤ _ := score_le_F (by omega) (by unfold admissible; omega)

/-- This form of the growth bound has no division or rounding. -/
theorem F_growth {n : ℤ} (hn : 8 ≤ n) : n * F n ≤ (n - 4) * F (n + 1) := by
  have ha := chosen_bounds hn
  have hx : 0 ≤ 4 * chosen n - 3 * (n - 4) := by omega
  have h := mul_nonneg hx (mul_pos (by decide : (0 : ℤ) < 6) (triple_pos ha.1)).le
  calc
    _ ≤ (n - 4) * (F n + 6 * 1 * triple (chosen n)) := by
      unfold F score
      linarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_leaves hn (by decide)) (by omega)

/-- A polynomial version of (1+1/n)^4 < n/(n-4). -/
theorem fourth_gap {n : ℤ} (hn : 8 ≤ n) : (n - 4) * (n + 1)^4 < n * n^4 := by
  apply lt_of_sub_pos
  rw [show n * n^4 - (n - 4) * (n + 1)^4 = 10 * n^3 + 20 * n^2 + 15 * n + 4 by ring]
  positivity

theorem F_density_step {n : ℤ} (hn : 8 ≤ n) :
    F n * (n + 1)^4 < F (n + 1) * n^4 := by
  apply lt_of_mul_lt_mul_left (a := n - 4) _ (by omega)
  calc
    _ = F n * ((n - 4) * (n + 1)^4) := by ring
    _ < F n * (n * n^4) := mul_lt_mul_of_pos_left (fourth_gap hn) (F_pos hn)
    _ = n * F n * n^4 := by ring
    _ ≤ (n - 4) * F (n + 1) * n^4 := mul_le_mul_of_nonneg_right (F_growth hn) (by positivity)
    _ = _ := by ring

theorem F_per_vertex_step {n : ℤ} (hn : 8 ≤ n) :
    F n * (n + 1) < F (n + 1) * n := by
  apply lt_of_mul_lt_mul_left (a := n - 4) _ (by omega)
  calc
    _ = F n * ((n - 4) * (n + 1)) := by ring
    _ < F n * (n * n) := mul_lt_mul_of_pos_left (by linarith) (F_pos hn)
    _ = n * F n * n := by ring
    _ ≤ (n - 4) * F (n + 1) * n := mul_le_mul_of_nonneg_right (F_growth hn) (by omega)
    _ = _ := by ring

/-- An elementary way to compose cross-multiplied density comparisons. -/
theorem ratio_trans {a b c x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hab : a * y < b * x) (hbc : b * z < c * y) : a * z < c * x := by
  apply lt_of_mul_lt_mul_left (a := y) _ hy.le
  calc
    _ = a * y * z := by ring
    _ < b * x * z := mul_lt_mul_of_pos_right hab hz
    _ = b * z * x := by ring
    _ < c * y * x := mul_lt_mul_of_pos_right hbc hx
    _ = _ := by ring

theorem ratio_of_steps {f g : ℤ → ℤ} {m n : ℤ}
    (gp : ∀ i, m ≤ i → 0 < g i)
    (hs : ∀ i, m ≤ i → f i * g (i + 1) < f (i + 1) * g i)
    (hmn : m < n) : f m * g n < f n * g m := by
  refine Int.leInduction (m := m + 1) (motive := fun i _ => f m * g i < f i * g m)
    (hs m le_rfl) ?_ n (by omega)
  intro k hk ih
  exact ratio_trans (gp m le_rfl) (gp k (by omega)) (gp (k + 1) (by omega)) ih
    (hs k (by omega))

theorem F_density {m n : ℤ} (hm : 8 ≤ m) (hmn : m < n) : F m * n^4 < F n * m^4 :=
  ratio_of_steps (f := F) (g := fun i => i^4) (fun i hi => pow_pos (by omega) _)
    (fun _ _ => F_density_step (by omega)) hmn

theorem F_per_vertex {m n : ℤ} (hm : 8 ≤ m) (hmn : m < n) : F m * n < F n * m :=
  ratio_of_steps (f := F) (g := fun i => i) (fun _ _ => by omega)
    (fun _ _ => F_per_vertex_step (by omega)) hmn

theorem H_per_vertex_step {n : ℤ} (hn : 8 ≤ n) :
    H n * (n + 1) < H (n + 1) * n := by
  apply lt_of_sub_pos
  have h₁ : 0 < n - 5 := by omega
  have h₂ : 0 < n - 6 := by omega
  rw [show H (n + 1) * n - H n * (n + 1) =
    24 * (n - 5) * (n - 6) * (2 * n + 7) by unfold H triple; ring]
  positivity

theorem H_per_vertex {m n : ℤ} (hm : 8 ≤ m) (hmn : m < n) : H m * n < H n * m :=
  ratio_of_steps (f := H) (g := fun i => i) (fun _ _ => by omega)
    (fun _ _ => H_per_vertex_step (by omega)) hmn

theorem H_growth {n : ℤ} (hn : 17 ≤ n) : (n - 4) * H (n + 1) < n * H n := by
  apply lt_of_sub_pos
  have h₁ : 0 < n - 5 := by omega
  have h₂ : 0 < n - 6 := by omega
  have h₃ : 0 < n - 16 := by omega
  rw [show n * H n - (n - 4) * H (n + 1) =
    24 * (n - 5) * (n - 6) * (n - 16) by unfold H triple; ring]
  positivity

theorem switch_values :
    F 39 = 842400 ∧ H 39 = 861696 ∧ F 40 = 947700 ∧ H 40 = 942480 := by decide

theorem H_lt_F {n : ℤ} (hn : 40 ≤ n) : H n < F n := by
  refine Int.leInduction (m := 40) (motive := fun i _ => H i < F i) (by decide) ?_ n hn
  intro i hi ih
  apply lt_of_mul_lt_mul_left (a := i - 4) _ (by omega)
  exact (H_growth (by omega)).trans_le
    ((mul_le_mul_of_nonneg_left ih.le (by omega)).trans (F_growth (by omega)))

theorem F_lt_H {n : ℤ} (hn : 8 ≤ n) (hn' : n ≤ 39) : F n < H n := by
  interval_cases n <;> decide

theorem sharp_switch {n : ℤ} (hn : 8 ≤ n) : H n < F n ↔ 40 ≤ n := by
  constructor
  · intro h
    by_contra ht
    exact (F_lt_H hn (by omega)).asymm h
  · exact H_lt_F

/-! ## Connected and disconnected numerical bounds -/

def leaves (n : ℤ) := 720 * (n - 7)

def connected (n : ℤ) : ℤ :=
  if n < 8 then 0 else if n = 8 then 20160 else max (leaves n) (max (H n) (F n))

def envelope (n : ℤ) : ℤ :=
  if n < 18 then 20160 * (n / 8) else if n < 40 then H n else F n

theorem leaves_vs_H {n : ℤ} (hn : 9 ≤ n) :
    (leaves n = H n ↔ n = 11) ∧ (leaves n < H n ↔ 12 ≤ n) := by
  by_cases hk : n ≤ 11
  · interval_cases n <;> decide
  have hp : H n - leaves n = 24 * (n - 7) * n * (n - 11) := by
    unfold H triple leaves
    ring
  have h₁ : 0 < n - 7 := by omega
  have h₂ : 0 < n - 11 := by omega
  have : 0 < H n - leaves n := by rw [hp]; positivity
  omega

theorem connected_late {n : ℤ} (hn : 18 ≤ n) : connected n = envelope n := by
  have h := (leaves_vs_H (n := n) (by omega)).2.mpr (by omega)
  unfold connected envelope
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases h₄ : n < 40
  · rw [ite_eq_left h₄, max_eq_left (F_lt_H (by omega) (by omega)).le, max_eq_right h.le]
  · have hh := H_lt_F (n := n) (by omega)
    rw [ite_eq_right h₄, max_eq_right hh.le, max_eq_right (h.trans hh).le]

theorem connected_small {n : ℤ} (hn : 0 ≤ n) (hn' : n < 18) :
    connected n ≤ envelope n ∧ (connected n = envelope n ↔ n ≤ 8) := by
  interval_cases n <;> decide

theorem connected_le_envelope {n : ℤ} (hn : 0 ≤ n) : connected n ≤ envelope n := by
  by_cases h : n < 18
  · exact (connected_small hn h).1
  · exact (connected_late (by omega)).le

theorem envelope_early_density {m : ℤ} (hm : 0 ≤ m) (hm' : m ≤ 18) :
    envelope m ≤ 2520 * m := by
  interval_cases m <;> decide

theorem envelope_density {m n : ℤ} (hm : 19 ≤ m) (hmn : m < n) :
    envelope m * n < envelope n * m := by
  unfold envelope
  rw [ite_eq_right (show ¬m < 18 by omega), ite_eq_right (show ¬n < 18 by omega)]
  by_cases hk : n < 40
  · rw [ite_eq_left (show m < 40 by omega), ite_eq_left hk]
    exact H_per_vertex (by omega) hmn
  rw [ite_eq_right hk]
  by_cases hj : m < 40
  · rw [ite_eq_left hj]
    exact (H_per_vertex (by omega) hmn).trans
      (mul_lt_mul_of_pos_right (H_lt_F (by omega)) (by omega))
  · rw [ite_eq_right hj]
    exact F_per_vertex (by omega) hmn

theorem envelope_beats_cliques {n : ℤ} (hn : 19 ≤ n) : 2520 * n < envelope n := by
  by_cases h : n = 19
  · subst n
    decide
  apply lt_of_mul_lt_mul_left (a := 19) _ (by decide)
  have he : 2520 * 19 < envelope 19 := by decide
  calc
    _ = 2520 * 19 * n := by ring
    _ < envelope 19 * n := mul_lt_mul_of_pos_right he (by omega)
    _ < envelope n * 19 := envelope_density (by decide) (by omega)
    _ = _ := by ring

theorem smaller_density {m n : ℤ} (hm : 0 < m) (hmn : m < n) (hn : 19 ≤ n) :
    envelope m * n < envelope n * m := by
  by_cases h : 19 ≤ m
  · exact envelope_density h hmn
  calc
    _ ≤ 2520 * m * n := mul_le_mul_of_nonneg_right
      (envelope_early_density (by omega) (by omega)) (by omega)
    _ = 2520 * n * m := by ring
    _ < _ := mul_lt_mul_of_pos_right (envelope_beats_cliques hn) hm

theorem split_strict {m k : ℤ} (hm : 0 < m) (hk : 0 < k) (hn : 18 ≤ m + k) :
    envelope m + envelope k < envelope (m + k) := by
  by_cases h : m + k = 18
  · rw [h, show envelope 18 = 41184 by decide]
    unfold envelope
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    omega
  have h₁ := smaller_density hm (show m < m + k by omega) (by omega)
  have h₂ := smaller_density hk (show k < m + k by omega) (by omega)
  apply lt_of_mul_lt_mul_left (a := m + k) _ (by omega)
  linarith only [h₁, h₂]

theorem split_bound {m k : ℤ} (hm : 0 ≤ m) (hk : 0 ≤ k) :
    envelope m + envelope k ≤ envelope (m + k) := by
  by_cases hm' : m = 0
  · subst m
    rw [show envelope 0 = 0 by decide, zero_add, zero_add]
  by_cases hk' : k = 0
  · subst k
    rw [show envelope 0 = 0 by decide, add_zero, add_zero]
  by_cases hn : 18 ≤ m + k
  · exact (split_strict (by omega) (by omega) hn).le
  unfold envelope
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  omega

/-- Component orders are positive integers. -/
def valid (parts : List ℤ) := ∀ i ∈ parts, 0 < i

theorem sum_nonneg {parts : List ℤ} (hp : valid parts) : 0 ≤ parts.sum := by
  induction parts with
  | nil => exact le_rfl
  | cons i l ih =>
    have hi := hp i (by simp)
    have hl := ih (fun j hj => hp j (by simp [hj]))
    rw [List.sum_cons]
    omega

/-- An upper bound for any finite list of component orders, including the empty list. -/
theorem components_bound {parts : List ℤ} (hp : valid parts) :
    (parts.map connected).sum ≤ envelope parts.sum := by
  induction parts with
  | nil => decide
  | cons i l ih =>
    have hi := hp i (by simp)
    have hl : valid l := fun j hj => hp j (by simp [hj])
    rw [List.map_cons, List.sum_cons, List.sum_cons]
    exact (add_le_add (connected_le_envelope hi.le) (ih hl)).trans
      (split_bound hi.le (sum_nonneg hl))

theorem components_late_eq {parts : List ℤ} (hp : valid parts) (hn : 18 ≤ parts.sum) :
    (parts.map connected).sum = envelope parts.sum ↔ parts.length = 1 := by
  match parts with
  | [] => simp at hn
  | [i] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hn
    simp [connected_late hn]
  | i :: j :: l =>
    have hi := hp i (by simp)
    have hj := hp j (by simp)
    have hl : valid (j :: l) := fun x hx => hp x (by simp [hx])
    have hn' := sum_nonneg (parts := l) (fun x hx => hp x (by simp [hx]))
    have hjl : 0 < (j :: l).sum := by rw [List.sum_cons]; omega
    rw [List.sum_cons] at hn
    have h := (add_le_add (connected_le_envelope hi.le) (components_bound hl)).trans_lt
      (split_strict hi hjl hn)
    rw [List.map_cons, List.sum_cons, List.sum_cons]
    exact iff_of_false h.ne (by simp)

theorem connected_nonneg (m : ℤ) : 0 ≤ connected m := by
  unfold connected
  split
  · exact le_rfl
  split
  · decide
  · exact le_trans (show 0 ≤ leaves m by unfold leaves; omega) (le_max_left _ _)

theorem clique_lower (parts : List ℤ) :
    20160 * (parts.count 8 : ℤ) ≤ (parts.map connected).sum := by
  induction parts with
  | nil => decide
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases h : i = 8
    · subst i
      rw [show connected 8 = 20160 by decide]
      simp only [List.count_cons_self]
      omega
    · rw [List.count_cons_of_ne h]
      have := connected_nonneg i
      omega

/-- At small orders a list is optimal exactly when it packs as many
eight-vertex components as possible. -/
theorem components_early_eq {parts : List ℤ} (hp : valid parts) (hn : parts.sum < 18) :
    (parts.map connected).sum = envelope parts.sum ↔
      (parts.count 8 : ℤ) = parts.sum / 8 := by
  constructor
  · induction parts with
    | nil => intro _; decide
    | cons i l ih =>
      have hi := hp i (by simp)
      have hl : valid l := fun j hj => hp j (by simp [hj])
      have hl' := sum_nonneg hl
      rw [List.sum_cons] at hn
      have h₁ := connected_small hi.le (by omega)
      have h₂ := components_bound hl
      have h₃ := split_bound hi.le hl'
      rw [List.map_cons, List.sum_cons, List.sum_cons]
      intro h
      have he : envelope i + envelope l.sum = envelope (i + l.sum) := by omega
      have hi' : i ≤ 8 := h₁.2.mp (by omega)
      have he' := ih hl (by omega) (by omega)
      unfold envelope at he
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left hn] at he
      by_cases h' : i = 8
      · subst i
        rw [List.count_cons_self]
        omega
      · rw [List.count_cons_of_ne h']
        omega
  · intro h
    apply le_antisymm (components_bound hp)
    unfold envelope
    rw [ite_eq_left hn, ← h]
    exact clique_lower parts

/-! ## Long cycles and the cost of a two-edge arm

The bound R is intentionally loose enough to cover either the direct proof with
marked pairs or the independent enumeration of exterior neighborhoods.
A₄(t) denotes four times the resulting upper bound for the t remaining vertices.
-/

def R (t : ℤ) := 72 * (t - 6) * (t - 7) + 6 * triple (t - 6)

def A₄ (t : ℤ) := max (4 * F t) (max (4 * R t) ((t - 4)^4))

def arm (t : ℤ) := 120 + 132 * (t - 6) + 18 * (t - 6) * (t - 7) + 2 * triple (t - 6)

theorem arm_expansion (t : ℤ) : arm t = 2 * t^3 - 24 * t^2 + 190 * t - 588 := by
  unfold arm triple
  ring

theorem R_dominates {t : ℤ} (ht : 8 ≤ t) :
    6 * triple (t - 5) ≤ R t ∧
    30 * (t - 6) + 36 * (t - 6) * (t - 7) + 4 * triple (t - 6) ≤ 3 * R t := by
  have h₁ : 0 ≤ t - 6 := by omega
  have h₂ : 0 ≤ t - 7 := by omega
  have h₃ : 0 ≤ t - 8 := by omega
  constructor
  · apply le_of_sub_nonneg
    rw [show R t - 6 * triple (t - 5) =
      54 * (t - 6) * (t - 7) by unfold R triple; ring]
    positivity
  · apply le_of_sub_nonneg
    rw [show 3 * R t -
        (30 * (t - 6) + 36 * (t - 6) * (t - 7) + 4 * triple (t - 6)) =
        (t - 6) * (14 * (t - 8)^2 + 194 * (t - 8) + 150) by
      unfold R triple
      ring]
    positivity

theorem A₄_dominates {t : ℤ} (ht : 6 ≤ t) :
    4 * F t ≤ A₄ t ∧ 4 * R t ≤ A₄ t ∧ 24 * triple (t - 5) ≤ A₄ t ∧
    (t - 4)^4 ≤ A₄ t ∧
    4 * (30 * (t - 6) + 36 * (t - 6) * (t - 7) + 4 * triple (t - 6)) ≤ 3 * A₄ t := by
  by_cases hk : t ≤ 7
  · interval_cases t <;> decide
  have hf : 4 * F t ≤ A₄ t := le_max_left _ _
  have hr : 4 * R t ≤ A₄ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have hq : (t - 4)^4 ≤ A₄ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have h₀ := R_dominates (t := t) (by omega)
  omega

theorem F_quarter {n : ℤ} (hn : 30 ≤ n) : n^4 < 4 * F n := by
  by_cases h : n = 30
  · subst n
    decide
  have hd := F_density (m := 30) (n := n) (by decide) (by omega)
  rw [show F 30 = 246240 by decide] at hd
  linarith only [hd, pow_pos (show 0 < n by omega) 4]

theorem F_third {n : ℤ} (hn : 40 ≤ n) : n^4 < 3 * F n := by
  by_cases h : n = 40
  · subst n
    decide
  have hd := F_density (m := 40) (n := n) (by decide) (by omega)
  rw [show F 40 = 947700 by decide] at hd
  linarith only [hd, pow_pos (show 0 < n by omega) 4]

theorem A₄_large {t : ℤ} (ht : 30 ≤ t) : A₄ t = 4 * F t := by
  have hx : 0 ≤ t - 30 := by omega
  have hr : 4 * R t < t^4 := by
    apply lt_of_sub_pos
    rw [show t^4 - 4 * R t =
      (t - 30)^4 + 96 * (t - 30)^3 + 3456 * (t - 30)^2 +
      56400 * (t - 30) + 359568 by unfold R triple; ring]
    positivity
  have hq : (t - 4)^4 < t^4 :=
    pow_lt_pow_left₀ (by omega) (by omega) (by decide)
  exact max_eq_left (max_le (hr.trans (F_quarter ht)).le (hq.trans (F_quarter ht)).le)

theorem A₄_small {t : ℤ} (ht : 9 ≤ t) (ht' : t ≤ 39) : A₄ t < 4 * H t := by
  interval_cases t <;> decide

theorem arm_beaten_by_leaf {t : ℤ} (ht : 30 ≤ t) : arm t < 6 * triple (chosen t) := by
  have ha := chosen_bounds (n := t) (by omega)
  have hx : 0 ≤ t - 30 := by omega
  have h₁ : 0 ≤ 3 * (t - 4) := by omega
  have h₂ : 0 ≤ 3 * (t - 4) - 4 := by omega
  have h₃ : 0 ≤ 3 * (t - 4) - 8 := by omega
  have hprod :
      3 * (t - 4) * (3 * (t - 4) - 4) * (3 * (t - 4) - 8) ≤
      4 * chosen t * (4 * chosen t - 4) * (4 * chosen t - 8) := by
    apply mul_le_mul _ (by omega) h₃ (mul_nonneg (by omega) (by omega))
    exact mul_le_mul ha.2.2.1 (by omega) h₂ (by omega)
  have hid :
      6 * (3 * (t - 4) * (3 * (t - 4) - 4) * (3 * (t - 4) - 8)) - 64 * arm t =
      2 * (17 * (t - 30)^3 + 1002 * (t - 30)^2 + 14908 * (t - 30) + 11736) := by
    rw [arm_expansion]
    ring
  have hp : 0 < 2 * (17 * (t - 30)^3 + 1002 * (t - 30)^2 + 14908 * (t - 30) + 11736) := by
    positivity
  unfold triple
  linarith only [hp, hid, hprod]

theorem arm_large {t q : ℤ} (ht : 30 ≤ t) (hq : 0 < q) :
    A₄ t + 4 * q * arm t < 4 * F (t + q) := by
  rw [A₄_large ht]
  have h := mul_lt_mul_of_pos_left (arm_beaten_by_leaf ht) hq
  have hk := add_leaves (n := t) (by omega) hq.le
  linarith only [h, hk]

theorem arm_base {t : ℤ} (ht : 7 ≤ t) (ht' : t < 30) :
    A₄ t + 8 * arm t < 4 * H (t + 2) ∧ arm t < 72 * (t - 5)^2 := by
  interval_cases t <;> decide

theorem arm_small {t q : ℤ} (ht : 6 ≤ t) (ht' : t < 30) (hq : 2 ≤ q) (hn : 9 ≤ t + q) :
    A₄ t + 4 * q * arm t < 4 * H (t + q) := by
  by_cases hk : t = 6
  · subst t
    rw [show A₄ 6 = 16 by decide, show arm 6 = 120 by decide]
    have h₀ : 0 ≤ q - 3 := by omega
    apply lt_of_sub_pos
    rw [show 4 * H (6 + q) - (16 + 4 * q * 120) =
      96 * (q - 3)^3 + 864 * (q - 3)^2 + 2016 * (q - 3) + 848 by unfold H triple; ring]
    positivity
  have h₀ : 0 ≤ q - 2 := by omega
  have h₁ : 0 ≤ t - 6 := by omega
  have hb := arm_base (t := t) (by omega) ht'
  have hg := mul_le_mul_of_nonneg_left hb.2.le h₀
  have hconv : H (t + 2) + (q - 2) * (72 * (t - 5)^2) ≤ H (t + q) := by
    apply le_of_sub_nonneg
    rw [show H (t + q) - (H (t + 2) + (q - 2) * (72 * (t - 5)^2)) =
      24 * q * (q - 2) * (q + 2 + 3 * (t - 6)) by unfold H triple; ring]
    positivity
  linarith only [hb.1, hg, hconv]

theorem connected_competitors {n : ℤ} (hn : 9 ≤ n) :
    leaves n ≤ connected n ∧ H n ≤ connected n ∧ F n ≤ connected n := by
  unfold connected
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- All orders, including arbitrarily many vertices in the removed components. -/
theorem one_anchor_strict {t q : ℤ} (ht : 6 ≤ t) (hq : 2 ≤ q) (hn : 9 ≤ t + q) :
    A₄ t + 4 * q * arm t < 4 * connected (t + q) := by
  by_cases hk : t < 30
  · exact (arm_small ht hk hq hn).trans_le
      (mul_le_mul_of_nonneg_left (connected_competitors hn).2.1 (by decide))
  · exact (arm_large (by omega) (by omega)).trans_le
      (mul_le_mul_of_nonneg_left (connected_competitors hn).2.2 (by decide))

/-! ## Remaining comparisons and equality boundaries -/

theorem optimizer_explicit {n a : ℤ} (hn : 8 ≤ n) (ha : admissible n a) :
    score n a = F n ↔
      a = chosen n ∨ ((n - 4) % 4 = 3 ∧ a = chosen n - 1) := by
  rw [score_eq_F_iff hn ha]
  rw [show chosen n = n - 4 - (n - 4) / 4 by unfold chosen; omega]
  omega

theorem private_count (n : ℤ) : n - 4 - chosen n = (n - 4) / 4 := by
  unfold chosen
  omega

theorem leaves_tight {n : ℤ} (hn : 9 ≤ n) : leaves n = connected n ↔ n ≤ 11 := by
  by_cases hk : n ≤ 11
  · interval_cases n <;> decide
  have hh := (leaves_vs_H hn).2.mpr (by omega)
  exact iff_of_false (hh.trans_le (connected_competitors hn).2.1).ne hk

theorem H_tight {n : ℤ} (hn : 9 ≤ n) : H n = connected n ↔ 11 ≤ n ∧ n ≤ 39 := by
  by_cases hk : n ≤ 11
  · interval_cases n <;> decide
  by_cases ht : 40 ≤ n
  · have hb := (H_lt_F ht).trans_le (connected_competitors hn).2.2
    exact iff_of_false hb.ne (by omega)
  have he := (leaves_vs_H hn).2.mpr (by omega)
  have hf := F_lt_H (n := n) (by omega) (by omega)
  unfold connected
  rw [ite_eq_right (by omega), ite_eq_right (by omega), max_eq_left hf.le, max_eq_right he.le]
  omega

theorem F_tight {n : ℤ} (hn : 9 ≤ n) : F n = connected n ↔ 40 ≤ n := by
  by_cases ht : 40 ≤ n
  · rw [connected_late (by omega)]
    unfold envelope
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  have hb := (F_lt_H (by omega) (by omega)).trans_le (connected_competitors hn).2.1
  exact iff_of_false hb.ne ht

theorem short_cycles_strict {n : ℤ} (hn : 9 ≤ n) : n^4 < 6 * connected n := by
  by_cases ht : 40 ≤ n
  · have h := F_third ht
    have hc := (connected_competitors hn).2.2
    have hf := F_pos (n := n) (by omega)
    omega
  have h : n ≤ 39 := by omega
  interval_cases n <;> decide

theorem antipodes_strict {n : ℤ} (hn : 9 ≤ n) : (n - 2)^3 < H n := by
  have hx : 0 ≤ n - 9 := by omega
  apply lt_of_sub_pos
  rw [show H n - (n - 2)^3 =
    23 * (n - 9)^3 + 195 * (n - 9)^2 + 477 * (n - 9) + 233 by unfold H triple; ring]
  positivity

theorem independent_exterior {n : ℤ} (hn : 9 ≤ n) :
    A₄ n ≤ 4 * connected n ∧ (A₄ n = 4 * connected n ↔ 40 ≤ n) := by
  by_cases ht : 40 ≤ n
  · rw [A₄_large (by omega), (F_tight hn).mpr ht]
    omega
  have h := A₄_small hn (by omega)
  have hk := (connected_competitors hn).2.1
  omega

theorem independent_other_strict {n : ℤ} (hn : 9 ≤ n) :
    R n < connected n ∧ (n - 4)^4 < 4 * connected n := by
  by_cases ht : 40 ≤ n
  · have hh : R n < H n := by
      have h₀ : 0 < n - 6 := by omega
      have h₁ : 0 < n - 7 := by omega
      have h₂ : 0 < n - 8 := by omega
      apply lt_of_sub_pos
      rw [show H n - R n = 18 * (n - 6) * (n - 7) * (n - 8) by unfold H R triple; ring]
      positivity
    have hq : (n - 4)^4 < n^4 :=
      pow_lt_pow_left₀ (by omega) (by omega) (by decide)
    exact ⟨hh.trans_le (connected_competitors hn).2.1,
      (hq.trans (F_quarter (by omega))).trans_le
      (mul_le_mul_of_nonneg_left (connected_competitors hn).2.2 (by decide))⟩
  have hb := A₄_dominates (t := n) (by omega)
  have hi := independent_exterior hn
  omega

/-- Here s is the number of vertices beyond the seven-cycle. -/
theorem seven_cycle_strict {s : ℤ} (hs : 2 ≤ s) :
    40 + 18 * s + 4 * s^2 < H (s + 7) ∧
    72 * s * (s + 1) < H (s + 7) ∧
    168 * s + 72 * s * (s - 1) < H (s + 7) ∧
    696 + 648 * (s - 1) < leaves (s + 7) := by
  have hx : 0 ≤ s - 2 := by omega
  have h₀ : 0 < s := by omega
  have h₁ : 0 < s - 1 := by omega
  have ha : 168 * s + 72 * s * (s - 1) < H (s + 7) := by
    apply lt_of_sub_pos
    rw [show H (s + 7) - (168 * s + 72 * s * (s - 1)) =
      24 * s * ((s - 2)^2 + 4 * (s - 2) + 2) by unfold H triple; ring]
    positivity
  have hb : 72 * s * (s + 1) < H (s + 7) := by linarith only [ha, h₀]
  refine ⟨?_, hb, ha, ?_⟩
  · linarith only [hb, mul_pos h₀ h₁, hs]
  · unfold leaves
    omega

/-- The nontrivial exterior star has p leaves and r exterior isolates. -/
theorem star_strict {p r : ℤ} (hp : 1 ≤ p) (hr : 0 ≤ r) (hs : 2 ≤ p + r) :
    72 * r * (r + 1) + p * (360 + 96 * r) < connected (p + r + 7) := by
  have hc := connected_competitors (n := p + r + 7) (by omega)
  have ha : 72 * r * (r + 1) + p * (360 + 96 * r) ≤
      72 * (p + r) * (p + r + 4) := by
    have hx : 0 ≤ p - 1 := by omega
    apply le_of_sub_nonneg
    rw [show 72 * (p + r) * (p + r + 4) - (72 * r * (r + 1) + p * (360 + 96 * r)) =
      72 * p * (p - 1) + 48 * p * r + 216 * r by ring]
    positivity
  apply ha.trans_lt
  by_cases hk : 4 ≤ p + r
  · apply lt_of_lt_of_le _ hc.2.1
    have h₀ : 0 ≤ p + r - 4 := by omega
    apply lt_of_sub_pos
    rw [show H (p + r + 7) - 72 * (p + r) * (p + r + 4) =
      24 * (p + r) * ((p + r - 4)^2 + 8 * (p + r - 4) + 6) by unfold H triple; ring]
    positivity
  · apply lt_of_lt_of_le _ hc.1
    have h₀ : 0 < 6 - (p + r) := by omega
    apply lt_of_sub_pos
    rw [show leaves (p + r + 7) - 72 * (p + r) * (p + r + 4) =
      72 * (p + r) * (6 - (p + r)) by unfold leaves; ring]
    positivity

/-! ## An aggregate numerical certificate

The graph arguments supply a component order, its path count, and one of the
listed inequalities. All claims from those inequalities to the final optimization
and numerical equality conditions are proved below.
-/

/-- Cases whose bounds are strictly smaller than the best connected count.
In the last four rows s denotes the number of vertices beyond a seven-cycle. -/
inductive Secondary (n w : ℤ) : Prop
  | short (hw : 6 * w ≤ n^4)
  | antipodal (hw : w ≤ (n - 2)^3)
  | star (p r : ℤ) (hp : 1 ≤ p) (hr : 0 ≤ r) (hn : n = p + r + 7)
      (hw : w ≤ 72 * r * (r + 1) + p * (360 + 96 * r))
  | anchor (t q : ℤ) (ht : 6 ≤ t) (hq : 2 ≤ q) (hn : n = t + q)
      (hw : 4 * w ≤ A₄ t + 4 * q * arm t)
  | runs (hw : w ≤ R n)
  | exceptional (hw : w ≤ 6 * triple (n - 5))
  | quartic (hw : 4 * w ≤ (n - 4)^4)
  | template (hw : 3 * w ≤
      30 * (n - 6) + 36 * (n - 6) * (n - 7) + 4 * triple (n - 6))
  | sparse (s : ℤ) (hn : n = s + 7) (hw : w ≤ 40 + 18 * s + 4 * s^2)
  | quadratic (s : ℤ) (hn : n = s + 7) (hw : w ≤ 72 * s * (s + 1))
  | two (s : ℤ) (hn : n = s + 7) (hw : w ≤ 168 * s + 72 * s * (s - 1))
  | chord (s : ℤ) (hn : n = s + 7) (hw : w ≤ 696 + 648 * (s - 1))

theorem secondary_strict {n w : ℤ} (hn : 9 ≤ n) (h : Secondary n w) : w < connected n := by
  have hc := connected_competitors hn
  cases h with
  | short hw =>
    have := short_cycles_strict hn
    omega
  | antipodal hw => exact hw.trans_lt ((antipodes_strict hn).trans_le hc.2.1)
  | star p r hp hr he hw =>
    subst n
    exact hw.trans_lt (star_strict hp hr (by omega))
  | anchor t q ht hq he hw =>
    subst n
    have := one_anchor_strict ht hq hn
    omega
  | runs hw => exact hw.trans_lt (independent_other_strict hn).1
  | exceptional hw =>
    exact hw.trans_lt ((R_dominates (by omega)).1.trans_lt (independent_other_strict hn).1)
  | quartic hw =>
    have := independent_other_strict hn
    omega
  | template hw =>
    have hh := R_dominates (t := n) (by omega)
    have := independent_other_strict hn
    omega
  | sparse s he hw =>
    subst n
    exact hw.trans_lt ((seven_cycle_strict (by omega)).1.trans_le hc.2.1)
  | quadratic s he hw =>
    subst n
    exact hw.trans_lt ((seven_cycle_strict (by omega)).2.1.trans_le hc.2.1)
  | two s he hw =>
    subst n
    exact hw.trans_lt ((seven_cycle_strict (by omega)).2.2.1.trans_le hc.2.1)
  | chord s he hw =>
    subst n
    exact hw.trans_lt ((seven_cycle_strict (by omega)).2.2.2.trans_le hc.1)

/-- The tag records which upper bound was supplied by the graph proof. -/
inductive Family
  | small | eight | leaf | pair | shared (a : ℤ) | secondary

def accepts (n w : ℤ) : Family → Prop
  | .small => n < 8 ∧ w ≤ 0
  | .eight => n = 8 ∧ w ≤ 20160
  | .leaf => 9 ≤ n ∧ w ≤ leaves n
  | .pair => 9 ≤ n ∧ w ≤ H n
  | .shared a => 9 ≤ n ∧ admissible n a ∧ w ≤ score n a
  | .secondary => 9 ≤ n ∧ Secondary n w

def tight (n w : ℤ) : Family → Prop
  | .small => w = 0
  | .eight => w = 20160
  | .leaf => n ≤ 11 ∧ w = leaves n
  | .pair => 11 ≤ n ∧ n ≤ 39 ∧ w = H n
  | .shared a => 40 ≤ n ∧ w = score n a ∧
      3 * (n - 4) - 1 ≤ 4 * a ∧ 4 * a ≤ 3 * (n - 4) + 3
  | .secondary => False

theorem component_certificate {n w : ℤ} {c : Family} (h : accepts n w c) :
    w ≤ connected n ∧ (w = connected n ↔ tight n w c) := by
  cases c <;> simp only [accepts, tight] at h ⊢
  · unfold connected
    rw [ite_eq_left h.1]
    omega
  · rw [h.1, show connected 8 = 20160 by decide]
    omega
  · have hc := connected_competitors h.1
    have ht := leaves_tight h.1
    omega
  · have hc := connected_competitors h.1
    have ht := H_tight h.1
    omega
  · have hc := connected_competitors h.1
    have ht := F_tight h.1
    have ha := score_le_F (by omega) h.2.1
    have he := score_eq_F_iff (by omega) h.2.1
    omega
  · have hs := secondary_strict h.1 h.2
    exact ⟨hs.le, iff_of_false hs.ne id⟩

structure Component where
  order : ℤ
  count : ℤ
  family : Family
  positive : 0 < order
  estimate : accepts order count family

def Component.optimal (c : Component) := tight c.order c.count c.family

theorem combine_component_bounds (xs : List Component) :
    (xs.map Component.count).sum ≤ ((xs.map Component.order).map connected).sum ∧
    ((xs.map Component.count).sum = ((xs.map Component.order).map connected).sum ↔
      ∀ c ∈ xs, c.optimal) := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    have hc := component_certificate c.estimate
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons]
    refine ⟨add_le_add hc.1 ih.1, ?_⟩
    constructor
    · intro he
      exact ⟨hc.2.mp (by omega), ih.2.mp (by omega)⟩
    · rintro ⟨ha, hb⟩
      rw [hc.2.mpr ha, ih.2.mpr hb]

def optimalSplit (orders : List ℤ) : Prop :=
  if orders.sum < 18 then (orders.count 8 : ℤ) = orders.sum / 8 else orders.length = 1

/-- All orders. This is conditional on the component estimates, with no numerical
side conditions left beyond the data recorded in Component. -/
theorem numerical_result (xs : List Component) :
    (xs.map Component.count).sum ≤ envelope (xs.map Component.order).sum ∧
    ((xs.map Component.count).sum = envelope (xs.map Component.order).sum ↔
      optimalSplit (xs.map Component.order) ∧ ∀ c ∈ xs, c.optimal) := by
  have hp : valid (xs.map Component.order) := by
    intro i hi
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hi
    exact c.positive
  have hc := combine_component_bounds xs
  have he := components_bound hp
  have hs : ((xs.map Component.order).map connected).sum =
      envelope (xs.map Component.order).sum ↔ optimalSplit (xs.map Component.order) := by
    unfold optimalSplit
    split
    · exact components_early_eq hp (by omega)
    · exact components_late_eq hp (by omega)
  refine ⟨hc.1.trans he, ?_⟩
  constructor
  · intro h
    exact ⟨hs.mp (by omega), hc.2.mp (by omega)⟩
  · rintro ⟨ha, hb⟩
    exact (hc.2.mpr hb).trans (hs.mpr ha)

/-! ## Numerical sharpness and an explicit asymptotic error bound -/

private def cliqueEight : Component :=
  ⟨8, 20160, .eight, by decide, ⟨rfl, le_rfl⟩⟩

private def remainder (n : ℤ) : List Component :=
  if h : 0 < n ∧ n < 8 then [⟨n, 0, .small, h.1, ⟨h.2, le_rfl⟩⟩] else []

private theorem remainder_data {n : ℤ} (hn : 0 ≤ n) (hn' : n < 8) :
    ((remainder n).map Component.order).sum = n ∧
    ((remainder n).map Component.count).sum = 0 := by
  unfold remainder
  split
  · simp
  · simp
    omega

/-- Lists with the numerical data of the lower-bound constructions. The graph
realizations and their path counts are separate combinatorial obligations. -/
theorem witnesses {n : ℤ} (hn : 0 ≤ n) :
    ∃ xs : List Component, (xs.map Component.order).sum = n ∧
      (xs.map Component.count).sum = envelope n := by
  by_cases h₄ : 40 ≤ n
  · have hb := chosen_bounds (n := n) (by omega)
    have ha : admissible n (chosen n) := by unfold admissible; omega
    let x : Component := ⟨n, F n, .shared (chosen n), by omega, ⟨by omega, ha, le_rfl⟩⟩
    refine ⟨[x], ?_, ?_⟩
    · simp [x]
    · simp [x, envelope, show ¬n < 18 by omega, show ¬n < 40 by omega]
  by_cases h₃ : 18 ≤ n
  · let x : Component := ⟨n, H n, .pair, by omega, ⟨by omega, le_rfl⟩⟩
    refine ⟨[x], ?_, ?_⟩
    · simp [x]
    · simp [x, envelope, show ¬n < 18 by omega, show n < 40 by omega]
  have he : envelope n = 20160 * (n / 8) := by unfold envelope; rw [ite_eq_left (by omega)]
  by_cases h₂ : 16 ≤ n
  · have hr := remainder_data (n := n - 16) (by omega) (by omega)
    refine ⟨cliqueEight :: cliqueEight :: remainder (n - 16), ?_⟩
    simp only [List.map_cons, List.sum_cons, cliqueEight]
    omega
  by_cases h₁ : 8 ≤ n
  · have hr := remainder_data (n := n - 8) (by omega) (by omega)
    refine ⟨cliqueEight :: remainder (n - 8), ?_⟩
    simp only [List.map_cons, List.sum_cons, cliqueEight]
    omega
  · have hr := remainder_data hn (by omega)
    exact ⟨remainder n, hr.1, by omega⟩

theorem numerical_maximum {n : ℤ} (hn : 0 ≤ n) :
    (∃ xs : List Component, (xs.map Component.order).sum = n ∧
      (xs.map Component.count).sum = envelope n) ∧
    ∀ xs : List Component, (xs.map Component.order).sum = n →
      (xs.map Component.count).sum ≤ envelope n ∧
      ((xs.map Component.count).sum = envelope n ↔
        optimalSplit (xs.map Component.order) ∧ ∀ c ∈ xs, c.optimal) := by
  refine ⟨witnesses hn, ?_⟩
  intro xs hx
  rw [← hx]
  exact numerical_result xs

private theorem product4_mono {a b c d a' b' c' d' : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ea : a ≤ a') (eb : b ≤ b') (ec : c ≤ c') (ed : d ≤ d') :
    a * b * c * d ≤ a' * b' * c' * d' := by
  have ha' := ha.trans ea
  have hb' := hb.trans eb
  have hc' := hc.trans ec
  apply mul_le_mul _ ed hd (by positivity)
  apply mul_le_mul _ ec hc (by positivity)
  exact mul_le_mul ea eb hb ha'

theorem F_sandwich {n : ℤ} (hn : 8 ≤ n) :
    81 * (n - 7)^4 ≤ 128 * F n ∧ 128 * F n ≤ 81 * (n - 3)^4 := by
  have ha := chosen_bounds hn
  have hform : 128 * F n =
      3 * (4 * (n - 4 - chosen n) * (4 * chosen n) *
        (4 * (chosen n - 1)) * (4 * (chosen n - 2))) := by
    unfold F score triple
    ring
  rw [hform]
  constructor
  · rw [show 81 * (n - 7)^4 =
      3 * ((n - 7) * (3 * (n - 7)) * (3 * (n - 7)) * (3 * (n - 7))) by ring]
    apply mul_le_mul_of_nonneg_left _ (by decide)
    apply product4_mono <;> omega
  · rw [show 81 * (n - 3)^4 =
      3 * ((n - 3) * (3 * (n - 3)) * (3 * (n - 3)) * (3 * (n - 3))) by ring]
    apply mul_le_mul_of_nonneg_left _ (by decide)
    apply product4_mono <;> omega

/-- In particular the eventual leading coefficient is 81/128. -/
theorem envelope_cubic_error {n : ℤ} (hn : 40 ≤ n) :
    0 < 81 * n^4 - 128 * envelope n ∧
    81 * n^4 - 128 * envelope n < 2268 * n^3 := by
  unfold envelope
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hs := F_sandwich (n := n) (by omega)
  have hu : (n - 3)^4 < n^4 := pow_lt_pow_left₀ (by omega) (by omega) (by decide)
  have hl : n^4 - (n - 7)^4 < 28 * n^3 := by
    apply lt_of_sub_pos
    rw [show 28 * n^3 - (n^4 - (n - 7)^4) =
      294 * (n - 7)^2 + 2744 * (n - 7) + 7203 by ring]
    have h₀ : 0 ≤ n - 7 := by omega
    positivity
  omega

/-! ## Kernel dependency checks -/

#print axioms score_eq_F_iff
#print axioms F_density
#print axioms F_per_vertex
#print axioms H_per_vertex
#print axioms switch_values
#print axioms sharp_switch

#print axioms connected_late
#print axioms split_strict
#print axioms components_bound
#print axioms components_late_eq
#print axioms components_early_eq

#print axioms A₄_dominates
#print axioms F_third
#print axioms A₄_large
#print axioms A₄_small
#print axioms arm_beaten_by_leaf
#print axioms one_anchor_strict

#print axioms optimizer_explicit
#print axioms leaves_tight
#print axioms H_tight
#print axioms F_tight
#print axioms short_cycles_strict
#print axioms antipodes_strict
#print axioms independent_exterior
#print axioms independent_other_strict
#print axioms seven_cycle_strict
#print axioms star_strict

#print axioms secondary_strict
#print axioms component_certificate
#print axioms numerical_result

#print axioms numerical_maximum
#print axioms F_sandwich
#print axioms envelope_cubic_error

end PathEight
