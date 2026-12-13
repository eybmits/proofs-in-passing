import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Verification of the central block estimate for paths of seven edges.

Weights are nonnegative real numbers. All finite sums count the two orders
of a pair separately before division by two. Graph-theoretic inputs at the
interface are stated explicitly.
-/

namespace Central
open Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- The sum of products over unordered pairs of different indices. -/
def pairs (s : Finset ι) (w : ι → ℝ) : ℝ :=
  (∑ i ∈ s, ∑ j ∈ s.erase i, w i * w j) / 2

theorem pairs_identity (s : Finset ι) (w : ι → ℝ) :
    2 * pairs s w + (∑ i ∈ s, w i ^ 2) = (∑ i ∈ s, w i) ^ 2 := by
  calc
    _ = ∑ i ∈ s, ((∑ j ∈ s.erase i, w i * w j) + w i * w i) := by
      rw [sum_add_distrib]
      simp only [pairs, pow_two]
      ring
    _ = ∑ i ∈ s, ∑ j ∈ s, w i * w j :=
      sum_congr rfl fun i hi => sum_erase_add s (fun j => w i * w j) hi
    _ = _ := by rw [pow_two, sum_mul]; simp_rw [mul_sum]

theorem pairs_insert (s : Finset ι) (w : ι → ℝ) {i : ι} (hi : i ∉ s) :
    pairs (insert i s) w = pairs s w + w i * ∑ j ∈ s, w j := by
  have h := pairs_identity (insert i s) w
  rw [sum_insert hi, sum_insert hi] at h
  linarith only [h, pairs_identity s w]

theorem sum_squares_le (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i ^ 2) ≤ (∑ i ∈ s, w i) ^ 2 := by
  have hp : 0 ≤ pairs s w := by
    unfold pairs
    exact div_nonneg (sum_nonneg fun i _ =>
      sum_nonneg fun j _ => mul_nonneg (hw i) (hw j)) (by norm_num)
  linarith only [hp, pairs_identity s w]

private theorem initial (b z p : ℝ) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hp : 2 * p ≤ z ^ 2) :
    6 * (b ^ 2 * p + b ^ 3 * z) ≤ (b + z) ^ 4 := by
  have h := mul_le_mul_of_nonneg_left hp (sq_nonneg b)
  have h₁ : 0 ≤ b ^ 2 * (b - z) ^ 2 := by positivity
  have h₂ : 0 ≤ b * z ^ 3 := by positivity
  linarith only [h, h₁, h₂, sq_nonneg (b*z), sq_nonneg (z^2)]

/-- Adding one height-three index of mass x pays for all its new pairs. -/
private theorem step (b z r u x : ℝ) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hr : 0 ≤ r) (hu : u ≤ r ^ 2) (hx : 0 ≤ x) :
    6 * (x ^ 2 * u + 2*b*z*x ^ 2 + 2*b ^ 2*x ^ 2) ≤
    (b+z+(x+r)) ^ 4 - (b+z+r) ^ 4 := by
  let n := b + z + r
  have hn : 0 ≤ n := by unfold n; positivity
  have ha : u + 2*b*z + 2*b^2 ≤ 2*n^2 := by
    unfold n
    linarith only [hu, sq_nonneg z, sq_nonneg r, mul_nonneg hb hz,
      mul_nonneg hb hr, mul_nonneg hz hr]
  have h := mul_le_mul_of_nonneg_left ha (sq_nonneg x)
  have h₁ : 0 ≤ n*x*(n-x)^2 := by positivity
  have h₂ : 6 * (x ^ 2 * u + 2*b*z*x ^ 2 + 2*b ^ 2*x ^ 2) ≤
      (n+x)^4 - n^4 := by
    linarith only [h, h₁, sq_nonneg (n*x), sq_nonneg (x^2)]
  rw [show b+z+(x+r) = n+x by unfold n; ring]
  exact h₂

/-- The five terms of the block estimate. A indexes arms of height three.
D indexes arms of height one or two. The weights may use different index
types and the block parameter b need only be nonnegative. -/
def budget {κ : Type*} [DecidableEq κ]
    (b : ℝ) (A : Finset ι) (D : Finset κ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  pairs A (fun i => x i ^ 2) +
  2*b*(∑ j ∈ D, y j)*(∑ i ∈ A, x i ^ 2) +
  b^2 * pairs D y + 2*b^2*(∑ i ∈ A, x i ^ 2) + b^3*(∑ j ∈ D, y j)

/-- Central-block inequality for arbitrary finite families of arm masses. -/
theorem budget_bound {κ : Type*} [DecidableEq κ]
    (b : ℝ) (A : Finset ι) (D : Finset κ) (x : ι → ℝ) (y : κ → ℝ)
    (hb : 0 ≤ b) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) :
    6 * budget b A D x y ≤ (b + (∑ j ∈ D, y j) + ∑ i ∈ A, x i)^4 := by
  have hz : 0 ≤ ∑ j ∈ D, y j := sum_nonneg fun j _ => hy j
  induction A using Finset.induction_on with
  | empty =>
    have hp : 2 * pairs D y ≤ (∑ j ∈ D, y j)^2 := by
      rw [← pairs_identity D y]
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => sq_nonneg (y j))
    simpa [budget, show pairs (∅ : Finset ι) (fun i => x i ^ 2) = 0 by simp [pairs]]
      using initial b _ _ hb hz hp
  | @insert i s hi ih =>
    have h := step b _ (∑ j ∈ s, x j) _ (x i) hb hz
      (sum_nonneg fun j _ => hx j) (sum_squares_le s x hx) (hx i)
    unfold budget at ih ⊢
    rw [pairs_insert s _ hi, sum_insert hi, sum_insert hi]
    linarith only [h, ih]

#print axioms budget_bound

/-! From a matrix of longest routes to the five terms. -/

private def mixed (b xi xj yi yj : ℝ) : ℝ :=
  2*b*(xi^2*yj + xj^2*yi) + 2*b*(xi^2+xj^2) + b^2*(yi+yj)

private def allowance (b xi xj yi yj : ℝ) : ℝ :=
  xi^2*xj^2 + b^2*(yi*yj) + mixed b xi xj yi yj

omit [DecidableEq ι] in
private theorem mixed_sum (s : Finset ι) (x y : ι → ℝ) (b : ℝ)
    (hcard : (s.card : ℝ) = b) :
    (∑ i ∈ s, ∑ j ∈ s, mixed b (x i) (x j) (y i) (y j)) =
    2 * (2*b*(∑ j ∈ s, y j)*(∑ i ∈ s, x i ^ 2)
         + 2*b^2*(∑ i ∈ s, x i ^ 2) + b^3*(∑ j ∈ s, y j)) := by
  simp only [mixed, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const,
    nsmul_eq_mul, hcard]
  ring

private theorem allowance_sum (s : Finset ι) (x y : ι → ℝ) (b : ℝ)
    (hcard : (s.card : ℝ) = b) (hb : 0 ≤ b) (hy : ∀ i, 0 ≤ y i) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, allowance b (x i) (x j) (y i) (y j))
       ≤ 2 * budget b s s x y := by
  have h :
      (∑ i ∈ s, ∑ j ∈ s.erase i, mixed b (x i) (x j) (y i) (y j))
       ≤ ∑ i ∈ s, ∑ j ∈ s, mixed b (x i) (x j) (y i) (y j) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum_of_subset_of_nonneg (erase_subset i s)
    intro j _ _
    have hi := hy i
    have hj := hy j
    unfold mixed
    positivity
  rw [mixed_sum s x y b hcard] at h
  simp only [allowance, budget, pairs, sum_add_distrib, ← mul_sum]
  linarith only [h]

/-- Local inputs on routes inside the central block. The numbers h and g are
the heights at the two different endpoints, d is the maximum internal length
and k counts internal routes of that length. -/
structure RouteBounds (b k : ℝ) (d h g : ℕ) : Prop where
  positive : 1 ≤ d
  short : d ≤ 6
  nonnegative : 0 ≤ k
  edge : d = 1 → k ≤ 1
  middle : 2 ≤ d → d ≤ 3 → k ≤ 2*b
  longer : 4 ≤ d → k ≤ b^2
  longArm : 4 ≤ d → h = 3 ∨ g = 3 → k ≤ 2*b

private def price (b : ℝ) (d h g : ℕ) : ℝ :=
  if d = 1 then 1 else if d ≤ 3 ∨ h = 3 ∨ g = 3 then 2*b else b^2

private theorem route_price {b k : ℝ} {d h g : ℕ} (H : RouteBounds b k d h g) :
    k ≤ price b d h g := by
  have hp := H.positive
  unfold price
  split
  · exact H.edge ‹d = 1›
  split
  · by_cases hd : d ≤ 3
    · exact H.middle (by omega) hd
    · exact H.longArm (by omega) (by omega)
  · exact H.longer (by omega)

/-- Upper bound on the number of maximum arms at one block vertex. -/
def armCap (h : ℕ) (t : ℝ) : ℝ :=
  if h = 0 then 1 else if h = 3 then t^2 else t

private def high (h : ℕ) (t : ℝ) : ℝ := if h = 3 then t else 0
private def low (h : ℕ) (t : ℝ) : ℝ := if h = 1 ∨ h = 2 then t else 0

private theorem local_price (b x y : ℝ) (h g d : ℕ) (hb : 2 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : h ≤ 3) (hg : g ≤ 3) (hd : d ≤ 6)
    (he : h+d+g = 7) :
    armCap h x * armCap g y * price b d h g ≤
      allowance b (high h x) (high g y) (low h x) (low g y) := by
  have hb₀ : 0 ≤ b := by linarith
  have h₁ : 0 ≤ b^2*x := by positivity
  have h₂ : 0 ≤ b^2*y := by positivity
  have h₃ : 0 ≤ b*x^2 := by positivity
  have h₄ : 0 ≤ b*y^2 := by positivity
  have h₅ : 0 ≤ b*(b-2)*(x*y) := by
    exact mul_nonneg (mul_nonneg hb₀ (sub_nonneg.mpr hb)) (mul_nonneg hx hy)
  have ed : d = 7-h-g := by omega
  subst d
  rcases (show h=0 ∨ h=1 ∨ h=2 ∨ h=3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show g=0 ∨ g=1 ∨ g=2 ∨ g=3 by omega) with rfl | rfl | rfl | rfl
  all_goals norm_num at hd
  all_goals norm_num [armCap, high, low, price, allowance, mixed]
  all_goals linarith only [h₁, h₂, h₃, h₄, h₅]

private theorem high_nonneg (h : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ high h x := by
  unfold high
  split <;> first | exact hx | exact le_rfl

private theorem low_nonneg (h : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ low h x := by
  unfold low
  split <;> first | exact hx | exact le_rfl

private theorem part_le (h : ℕ) {x : ℝ} (hx : 0 ≤ x) : low h x + high h x ≤ x := by
  unfold low high
  split <;> split
  · omega
  · simp
  · simp
  · simpa using hx

/-- Number for one ordered endpoint pair. An internal length d is counted
only when combining the three longest pieces gives exactly seven edges. -/
def term (h g d : ℕ) (u v k : ℝ) : ℝ :=
  if h+d+g = 7 then u*v*k else 0

private theorem local_bound (b x y u v k : ℝ) (h g d : ℕ) (hb : 2 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hh : h ≤ 3) (hg : g ≤ 3)
    (ux : u ≤ armCap h x) (vy : v ≤ armCap g y) (hk : RouteBounds b k d h g) :
    term h g d u v k ≤ allowance b (high h x) (high g y) (low h x) (low g y) := by
  unfold term
  split
  · next he =>
    have h₁ := mul_le_mul ux vy hv (hu.trans ux)
    have h₂ := mul_le_mul h₁ (route_price hk) hk.nonnegative
      (mul_nonneg (hu.trans ux) (hv.trans vy))
    exact h₂.trans (local_price b x y h g d hb hx hy hh hg hk.short he)
  · have hb₀ : 0 ≤ b := by linarith
    have hx₀ := low_nonneg h hx
    have hy₀ := low_nonneg g hy
    unfold allowance mixed
    positivity

/-- The route matrix counts oriented pairs in both directions. -/
def routeTotal (s : Finset ι) (h : ι → ℕ) (d : ι → ι → ℕ)
    (u : ι → ℝ) (k : ι → ι → ℝ) : ℝ :=
  (∑ i ∈ s, ∑ j ∈ s.erase i, term (h i) (h j) (d i j) (u i) (u j) (k i j)) / 2

/-- A central block of at least two vertices. For each vertex, t is the
attached mass, h the arm height and u the number of maximum arms. For each
pair, d is the internal length and k the number of maximum internal routes.
This statement uses only the local hypotheses on each index or index pair. -/
theorem route_bound (s : Finset ι) (t : ι → ℝ) (h : ι → ℕ)
    (d : ι → ι → ℕ) (u : ι → ℝ) (k : ι → ι → ℝ)
    (hs : 2 ≤ s.card) (ht : ∀ i, 0 ≤ t i)
    (hh : ∀ i ∈ s, h i ≤ 3)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ armCap (h i) (t i))
    (hk : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      RouteBounds s.card (k i j) (d i j) (h i) (h j)) :
    6 * routeTotal s h d u k ≤ ((s.card : ℝ) + ∑ i ∈ s, t i)^4 := by
  let b : ℝ := s.card
  have hb : (2 : ℝ) ≤ b := by unfold b; exact_mod_cast hs
  have hb₀ : 0 ≤ b := by linarith
  let x (i : ι) := high (h i) (t i)
  let y (i : ι) := low (h i) (t i)
  have hx : ∀ i, 0 ≤ x i := fun i => high_nonneg _ (ht i)
  have hy : ∀ i, 0 ≤ y i := fun i => low_nonneg _ (ht i)
  have htotal :
      (∑ i ∈ s, ∑ j ∈ s.erase i, term (h i) (h j) (d i j) (u i) (u j) (k i j))
       ≤ 2 * budget b s s x y := by
    apply le_trans _ (allowance_sum s x y b rfl hb₀ hy)
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    exact local_bound b _ _ _ _ _ _ _ _ hb (ht i) (ht j) (hu i hi).1 (hu j hj).1
      (hh i hi) (hh j hj) (hu i hi).2 (hu j hj).2 (hk i hi j hj (Ne.symm hne))
  have hmass : b + (∑ i ∈ s, y i) + (∑ i ∈ s, x i) ≤ b + ∑ i ∈ s, t i := by
    rw [add_assoc, ← sum_add_distrib]
    exact add_le_add_right (sum_le_sum fun i _ => part_le (h i) (ht i)) _
  have hbudget := budget_bound b s s x y hb₀ hx hy
  have hx₀ : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
  have hy₀ : 0 ≤ ∑ i ∈ s, y i := sum_nonneg fun i _ => hy i
  have hp := pow_le_pow_left₀ (by positivity) hmass 4
  unfold routeTotal
  change _ ≤ (b + ∑ i ∈ s, t i)^4
  linarith only [htotal, hbudget, hp]

#print axioms route_bound

/-! Simple arms in a graph given by its symmetric adjacency relation E. -/

/-- Every list of length n over a finite vertex set. -/
def words (S : Finset ι) : ℕ → Finset (List ι)
  | 0 => {[]}
  | n+1 => (S ×ˢ words S n).image (fun p => p.1 :: p.2)

theorem mem_words (S : Finset ι) (p : List ι) (n : ℕ) :
    p ∈ words S n ↔ p.length = n ∧ ∀ v ∈ p, v ∈ S := by
  induction n generalizing p with
  | zero => cases p <;> simp [words]
  | succ n ih =>
    cases p <;> simp [words, ih, and_assoc, and_left_comm, and_comm]

/-- An arm is represented by the list of vertices after the fixed root. -/
def IsArm (E : ι → ι → Prop) (T : Finset ι) (r : ι) (p : List ι) : Prop :=
  (∀ v ∈ p, v ∈ T) ∧ (r :: p).Nodup ∧ (r :: p).IsChain E

def HeightAtMost (E : ι → ι → Prop) (T : Finset ι) (r : ι) (h : ℕ) : Prop :=
  ∀ p : List ι, IsArm E T r p → p.length ≤ h

def arms (E : ι → ι → Prop) (T : Finset ι) (r : ι) (h : ℕ) : Finset (List ι) := by
  classical
  exact (words T h).filter (IsArm E T r)

theorem mem_arms {E : ι → ι → Prop} {T : Finset ι} {r : ι} {h : ℕ} {p : List ι} :
    p ∈ arms E T r h ↔ p.length = h ∧ IsArm E T r p := by
  classical
  simp only [arms, mem_filter, mem_words, IsArm, and_assoc, and_self_left]

variable {E : ι → ι → Prop} {T : Finset ι} {r : ι}

/-- At height two the tip determines the intermediate vertex. -/
theorem arms_two (sym : ∀ {i j}, E i j → E j i) (h : HeightAtMost E T r 2) :
    (arms E T r 2).card ≤ T.card := by
  apply card_le_card_of_injOn (fun p : List ι => p.getLastD r)
  · intro p hp
    obtain ⟨hl, hm, _⟩ := mem_arms.mp hp
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    exact hm b (by simp)
  · intro p hp q hq he
    obtain ⟨hl, hm, hn, hc⟩ := mem_arms.mp hp
    obtain ⟨hl', hm', hn', hc'⟩ := mem_arms.mp hq
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    obtain ⟨c, d, rfl⟩ := List.length_eq_two.mp hl'
    change b = d at he
    subst d
    by_cases hac : a = c
    · simp [hac]
    have longer : IsArm E T r [a,b,c] := by
      simp [IsArm] at hm hm' hn hn' hc hc' ⊢
      have hbc : E b c := sym hc'.2
      grind
    have impossible := h _ longer
    simp at impossible

/-- At height three the first vertex after the root and the tip determine
the entire arm. -/
theorem arms_three (sym : ∀ {i j}, E i j → E j i) (h : HeightAtMost E T r 3) :
    (arms E T r 3).card ≤ T.card ^ 2 := by
  rw [pow_two, ← card_product]
  apply card_le_card_of_injOn (fun p : List ι => (p.headD r, p.getLastD r))
  · intro p hp
    obtain ⟨hl, hm, _⟩ := mem_arms.mp hp
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
    exact mem_product.mpr ⟨hm a (by simp), hm c (by simp)⟩
  · intro p hp q hq he
    obtain ⟨hl, hm, hn, hc⟩ := mem_arms.mp hp
    obtain ⟨hl', hm', hn', hc'⟩ := mem_arms.mp hq
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
    obtain ⟨u, v, w, rfl⟩ := List.length_eq_three.mp hl'
    change (a,c) = (u,w) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    by_cases hbv : b = v
    · simp [hbv]
    have longer : IsArm E T r [a,b,c,v] := by
      simp [IsArm] at hm hm' hn hn' hc hc' ⊢
      have hcv : E c v := sym hc'.2.2
      grind
    have impossible := h _ longer
    simp at impossible

theorem arm_bound (sym : ∀ {i j}, E i j → E j i)
    {h : ℕ} (ht : HeightAtMost E T r h) (hh : h ≤ 3) :
    ((arms E T r h).card : ℝ) ≤ armCap h T.card := by
  classical
  have hw : (arms E T r h).card ≤ (words T h).card := card_le_card (filter_subset _ _)
  rcases (show h=0 ∨ h=1 ∨ h=2 ∨ h=3 by omega) with rfl | rfl | rfl | rfl
  · simp [words] at hw
    simp [armCap]
    exact hw
  · have hh' : (words T 1).card ≤ T.card := by
      rw [words]
      apply le_trans card_image_le
      simp [words]
    simp [armCap]
    exact hw.trans hh'
  · simp [armCap]
    exact arms_two sym ht
  · norm_num [armCap]
    exact_mod_cast arms_three sym ht

#print axioms arm_bound

/-! Internal routes. The two endpoints are fixed. The list stores only
the vertices strictly between them. -/

def routes (E : ι → ι → Prop) (B : Finset ι) (i j : ι) (d : ℕ) :
    Finset (List ι) := by
  classical
  exact (words B (d-1)).filter fun p =>
    (i :: (p ++ [j])).Nodup ∧ (i :: (p ++ [j])).IsChain E

theorem mem_routes {B : Finset ι} {i j : ι} {d : ℕ} {p : List ι} :
    p ∈ routes E B i j d ↔ p.length = d-1 ∧ (∀ v ∈ p, v ∈ B) ∧
      (i :: (p ++ [j])).Nodup ∧ (i :: (p ++ [j])).IsChain E := by
  classical
  simp only [routes, mem_filter, mem_words, and_assoc]

theorem routes_one (E : ι → ι → Prop) (B : Finset ι) (i j : ι) :
    (routes E B i j 1).card ≤ 1 := by
  classical
  unfold routes
  apply le_trans (card_le_card (filter_subset _ _))
  simp [words]

theorem routes_two (E : ι → ι → Prop) (B : Finset ι) (i j : ι) :
    (routes E B i j 2).card ≤ B.card := by
  classical
  unfold routes
  apply le_trans (card_le_card (filter_subset _ _))
  change (words B 1).card ≤ B.card
  rw [words]
  apply le_trans card_image_le
  simp [words]

/-- In a family of oriented edges with no two disjoint edges, every edge
meets a single vertex, or all edges are contained in a triangle. -/
theorem intersecting_edges (S : Finset (List ι)) (B : Finset ι)
    (form : ∀ p ∈ S, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ p = [a,b])
    (meet : ∀ a b c d, [a,b] ∈ S → [c,d] ∈ S → a=c ∨ a=d ∨ b=c ∨ b=d) :
    S.card ≤ 2 * B.card := by
  by_cases star : ∃ a, ∀ b c, [b,c] ∈ S → b = a ∨ c = a
  · obtain ⟨a, ha⟩ := star
    have cover : S ⊆ B.image (fun i => [a,i]) ∪ B.image (fun i => [i,a]) := by
      intro p hp
      obtain ⟨b, hb, c, hc, _, rfl⟩ := form p hp
      rcases ha b c hp with rfl | rfl
      · exact mem_union_left _ (mem_image.mpr ⟨c, hc, rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨b, hb, rfl⟩)
    rw [two_mul]
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
  have avoid (a : ι) : ∃ u v, [u,v] ∈ S ∧ u ≠ a ∧ v ≠ a := by
    by_contra hn
    apply star
    refine ⟨a, fun b c hbc => ?_⟩
    by_cases h : b = a
    · exact Or.inl h
    · exact Or.inr (by by_contra hc; exact hn ⟨b,c,hbc,h,hc⟩)
  by_cases empty : S = ∅
  · simp [empty]
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := form p hp
  obtain ⟨c, d, hcd, hca, hda⟩ := avoid a
  obtain ⟨e, f, hef, heb, hfb⟩ := avoid b
  have h₁ := meet a b c d hp hcd
  have h₂ := meet a b e f hp hef
  have h₃ := meet c d e f hcd hef
  have hc : c ∈ B ∧ d ∈ B ∧ c ≠ d := by
    obtain ⟨u, hu, v, hv, huv, heq⟩ := form _ hcd
    simp at heq
    grind
  let z := if c = b then d else c
  have hz : z ∈ B ∧ z ≠ a ∧ z ≠ b := by unfold z; split <;> grind
  have hB : 3 ≤ B.card := by
    have sub : ({a,b,z} : Finset ι) ⊆ B := by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hz.1
    have three : ({a,b,z} : Finset ι).card = 3 := by
      simp [hab, Ne.symm hz.2.1, Ne.symm hz.2.2]
    exact three ▸ card_le_card sub
  let L : List (List ι) := [[a,b], [b,a], [a,z], [z,a], [b,z], [z,b]]
  have cover : S ⊆ L.toFinset := by
    intro p hp'
    obtain ⟨i, hi, j, hj, hij, rfl⟩ := form p hp'
    have g₁ := meet a b i j hp hp'
    have g₂ := meet c d i j hcd hp'
    have g₃ := meet e f i j hef hp'
    simp [L]
    unfold z
    split <;> grind
  have h6 : S.card ≤ 6 := (card_le_card cover).trans (List.toFinset_card_le L)
  omega

omit [DecidableEq ι] in
/-- There is no simple cycle of length six with all vertices in B. -/
def NoSix (E : ι → ι → Prop) (B : Finset ι) : Prop :=
  ∀ a b c d e f, (∀ v ∈ [a,b,c,d,e,f], v ∈ B) →
    [a,b,c,d,e,f].Nodup → ¬ [a,b,c,d,e,f,a].IsChain E

theorem routes_three {B : Finset ι} {i j : ι} (hi : i ∈ B) (hj : j ∈ B)
    (sym : ∀ {i j}, E i j → E j i) (free : NoSix E B) :
    (routes E B i j 3).card ≤ 2 * B.card := by
  apply intersecting_edges
  · intro p hp
    obtain ⟨hl, hm, hn, _⟩ := mem_routes.mp hp
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
    simp at hm hn
    exact ⟨a,hm.1,b,hm.2,hn.2.1.1,rfl⟩
  · intro a b c d hab hcd
    obtain ⟨_, hm, hn, hc⟩ := mem_routes.mp hab
    obtain ⟨_, hm', hn', hc'⟩ := mem_routes.mp hcd
    simp at hm hn hc hm' hn' hc'
    by_contra hdisjoint
    apply free i a b j d c
    · simp [hi,hj,hm,hm']
    · simp
      grind
    · simp [hc, sym hc'.1, sym hc'.2.1, sym hc'.2.2]

#print axioms routes_three

/-! Combining the verified arm, route and sum estimates. -/

/-- Oriented copies of the eight-vertex path as lists of graph vertices. -/
def paths8 (E : ι → ι → Prop) (V : Finset ι) : Finset (List ι) := by
  classical
  exact (words V 8).filter fun p => p.Nodup ∧ p.IsChain E

theorem mem_paths8 {V : Finset ι} {p : List ι} :
    p ∈ paths8 E V ↔ p.length = 8 ∧ (∀ v ∈ p, v ∈ V) ∧ p.Nodup ∧ p.IsChain E := by
  classical
  simp only [paths8, mem_filter, mem_words, and_assoc]

/-- A certificate that the path passes through a block, with no maximality
conditions on the pieces. The list w omits both internal route endpoints. -/
def Split (E : ι → ι → Prop) (B : Finset ι) (T : ι → Finset ι) (p : List ι) : Prop :=
  ∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧ ∃ a c w : List ι,
    IsArm E (T i) i a ∧ IsArm E (T j) j c ∧
    w ∈ routes E B i j (w.length+1) ∧
    p = a.reverse ++ (i :: (w ++ (j :: c)))

private def pieces (E : ι → ι → Prop) (B : Finset ι)
    (T : ι → Finset ι) (h : ι → ℕ) (d : ι → ι → ℕ) (i j : ι) :
    Finset (List ι) :=
  if h i + d i j + h j = 7 then
    ((arms E (T i) i (h i) ×ˢ arms E (T j) j (h j)) ×ˢ routes E B i j (d i j)).image
      fun z => z.1.1.reverse ++ (i :: (z.2 ++ (j :: z.1.2)))
  else ∅

/-- Geometric inputs for the central block. The two remaining multiplicity
assumptions concern only internal routes of at least four edges. -/
structure LocalBounds (E : ι → ι → Prop) (B : Finset ι)
    (T : ι → Finset ι) (h : ι → ℕ) (d : ι → ι → ℕ) : Prop where
  size : 2 ≤ B.card
  symm : ∀ {i j}, E i j → E j i
  noSix : NoSix E B
  height : ∀ i ∈ B, h i ≤ 3
  armMax : ∀ i ∈ B, HeightAtMost E (T i) i (h i)
  length : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ d i j ∧ d i j ≤ 6
  routeMax : ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
    ∀ w : List ι, w ∈ routes E B i j (w.length+1) → w.length+1 ≤ d i j
  longRoutes : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 4 ≤ d i j →
    (routes E B i j (d i j)).card ≤ B.card^2
  longRoutesAtArm : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 4 ≤ d i j →
    h i = 3 ∨ h j = 3 → (routes E B i j (d i j)).card ≤ 2*B.card

structure BlockBounds (E : ι → ι → Prop) (B : Finset ι)
    (T : ι → Finset ι) (h : ι → ℕ) (d : ι → ι → ℕ) : Prop
    extends LocalBounds E B T h d where
  compatible : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → h i + d i j + h j ≤ 7

variable {B V : Finset ι} {U : ι → Finset ι} {h : ι → ℕ} {d : ι → ι → ℕ}

private theorem internal_bounds (H : BlockBounds E B U h d)
    {i j : ι} (hi : i ∈ B) (hj : j ∈ B) (hne : i ≠ j) :
    RouteBounds B.card (routes E B i j (d i j)).card (d i j) (h i) (h j) := by
  have hl := H.length i hi j hj hne
  refine ⟨hl.1, hl.2, Nat.cast_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro he
    rw [he]
    exact_mod_cast routes_one E B i j
  · intro ha hb
    rcases (show d i j = 2 ∨ d i j = 3 by omega) with he | he <;> rw [he]
    · have h₂ := routes_two E B i j
      have h' : (routes E B i j 2).card ≤ 2*B.card := by omega
      exact_mod_cast h'
    · exact_mod_cast routes_three hi hj H.symm H.noSix
  · intro ha
    exact_mod_cast H.longRoutes i hi j hj hne ha
  · intro ha hb
    exact_mod_cast H.longRoutesAtArm i hi j hj hne ha hb

private theorem split_cover (H : BlockBounds E B U h d)
    (hs : ∀ p ∈ paths8 E V, Split E B U p) :
    paths8 E V ⊆ B.biUnion (fun i => (B.erase i).biUnion (pieces E B U h d i)) := by
  intro p hp
  have hl := (mem_paths8.mp hp).1
  obtain ⟨i, hi, j, hj, hne, a, c, w, ha, hc, hw, he⟩ := hs p hp
  have ha' := H.armMax i hi a ha
  have hc' := H.armMax j hj c hc
  have hw' := H.routeMax i hi j hj hne w hw
  have hsum := H.compatible i hi j hj hne
  rw [he] at hl
  simp only [List.length_append, List.length_reverse, List.length_cons] at hl
  have h₁ : a.length = h i := by omega
  have h₂ : c.length = h j := by omega
  have h₃ : w.length+1 = d i j := by omega
  have h₄ : h i + d i j + h j = 7 := by omega
  rw [h₃] at hw
  refine mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨Ne.symm hne, hj⟩, ?_⟩⟩
  rw [pieces, ite_eq_left h₄]
  exact mem_image.mpr ⟨((a,c),w), mem_product.mpr ⟨mem_product.mpr
    ⟨mem_arms.mpr ⟨h₁,ha⟩, mem_arms.mpr ⟨h₂,hc⟩⟩, hw⟩, he.symm⟩

private theorem piece_count (i j : ι) :
    ((pieces E B U h d i j).card : ℝ) ≤ term (h i) (h j) (d i j)
      (arms E (U i) i (h i)).card (arms E (U j) j (h j)).card
      (routes E B i j (d i j)).card := by
  unfold pieces term
  split
  · have hc : ((arms E (U i) i (h i) ×ˢ arms E (U j) j (h j)) ×ˢ
        routes E B i j (d i j)).card =
        (arms E (U i) i (h i)).card * (arms E (U j) j (h j)).card *
        (routes E B i j (d i j)).card := by simp only [card_product]
    exact_mod_cast card_image_le.trans_eq hc
  · simp

private theorem assembly_bound (H : BlockBounds E B U h d)
    (hs : ∀ p ∈ paths8 E V, Split E B U p) :
    ((paths8 E V).card : ℝ) / 2 ≤ routeTotal B h d
      (fun i => (arms E (U i) i (h i)).card)
      (fun i j => (routes E B i j (d i j)).card) := by
  have hc : (paths8 E V).card ≤ ∑ i ∈ B, ∑ j ∈ B.erase i, (pieces E B U h d i j).card :=
    (card_le_card (split_cover H hs)).trans
      (card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le))
  have hr := Nat.cast_le (α := ℝ) |>.mpr hc
  simp only [Nat.cast_sum] at hr
  unfold routeTotal
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact hr.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => piece_count i j)

/-- Conditional graph theorem. Given a central block and the remaining
structural inputs, this bounds the actual set of simple paths of order
eight, counted up to reversal. -/
theorem central_bound (H : BlockBounds E B U h d)
    (mass : B.card + ∑ i ∈ B, (U i).card ≤ V.card)
    (hs : ∀ p ∈ paths8 E V, Split E B U p) :
    ((paths8 E V).card : ℝ) / 2 ≤ (V.card : ℝ)^4 / 6 := by
  let t (i : ι) : ℝ := (U i).card
  let u (i : ι) : ℝ := (arms E (U i) i (h i)).card
  let k (i j : ι) : ℝ := (routes E B i j (d i j)).card
  have hbound := route_bound B t h d u k H.size (fun _ => Nat.cast_nonneg _)
    H.height (fun i hi => ⟨Nat.cast_nonneg _, arm_bound H.symm (H.armMax i hi)
    (H.height i hi)⟩) (fun _ hi _ hj hne => internal_bounds H hi hj hne)
  have hm : (B.card : ℝ) + (∑ i ∈ B, t i) ≤ (V.card : ℝ) := by
    unfold t
    exact_mod_cast mass
  have hn : 0 ≤ ∑ i ∈ B, t i := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hp := pow_le_pow_left₀ (by positivity) hm 4
  have ha : ((paths8 E V).card : ℝ) / 2 ≤ routeTotal B h d u k := assembly_bound H hs
  linarith only [hbound, hp, ha]

#print axioms central_bound

/-! Obtaining the split from the way exterior components attach to B. -/

/-- In a block, every exterior vertex belongs to the branch of exactly one
root, and all edges leaving that branch go through the root. -/
structure Attachments (E : ι → ι → Prop) (V B : Finset ι) (U : ι → Finset ι) : Prop where
  inside : B ⊆ V
  region : ∀ i ∈ B, U i ⊆ V
  exterior : ∀ i ∈ B, ∀ v ∈ U i, v ∉ B
  cover : ∀ v ∈ V, v ∉ B → ∃ i ∈ B, v ∈ U i
  separate : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (U i) (U j)
  contact : ∀ i ∈ B, ∀ v ∈ U i, ∀ w ∈ V, E v w → w ∈ U i ∨ w = i

theorem attachment_mass (P : Attachments E V B U) :
    B.card + ∑ i ∈ B, (U i).card ≤ V.card := by
  have pair : (B : Set ι).PairwiseDisjoint U :=
    fun _ hi _ hj hne => P.separate _ hi _ hj hne
  have hd : Disjoint B (B.biUnion U) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp h
    exact P.exterior i hi x hxi hx
  have incl : B ∪ B.biUnion U ⊆ V := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact P.inside hx
    · obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      exact P.region i hi hxi
  rw [← card_biUnion pair, ← card_union_of_disjoint hd]
  exact card_le_card incl

omit [DecidableEq ι] in
def Simple (E : ι → ι → Prop) (V : Finset ι) (p : List ι) : Prop :=
  (∀ x ∈ p, x ∈ V) ∧ p.Nodup ∧ p.IsChain E

omit [DecidableEq ι] in
private theorem simple_left {p q : List ι} (hp : Simple E V (p ++ q)) :
    Simple E V p :=
  ⟨fun x hx => hp.1 x (List.mem_append_left _ hx), (List.nodup_append.mp hp.2.1).1,
   hp.2.2.left_of_append⟩

omit [DecidableEq ι] in
private theorem simple_right {p q : List ι} (hp : Simple E V (p ++ q)) :
    Simple E V q :=
  ⟨fun x hx => hp.1 x (List.mem_append_right _ hx), (List.nodup_append.mp hp.2.1).2.1,
   hp.2.2.right_of_append⟩

omit [DecidableEq ι] in
private theorem simple_reverse (sym : ∀ {i j}, E i j → E j i) {p : List ι}
    (hp : Simple E V p) : Simple E V p.reverse := by
  refine ⟨fun x hx => hp.1 x (List.mem_reverse.mp hx), List.nodup_reverse.mpr hp.2.1, ?_⟩
  have he : (fun a b => E b a) = E := by
    funext a b
    exact propext ⟨sym, sym⟩
  rw [List.isChain_reverse, he]
  exact hp.2.2

private theorem first_hit (B : Finset ι) (p : List ι) (hit : ∃ v ∈ p, v ∈ B) :
    ∃ a i q, i ∈ B ∧ (∀ v ∈ a, v ∉ B) ∧ p = a ++ (i :: q) := by
  induction p with
  | nil => simp at hit
  | cons u p ih =>
    by_cases hu : u ∈ B
    · exact ⟨[], u, p, hu, by simp, rfl⟩
    obtain ⟨v,hv,hB⟩ := hit
    have hv' : v ∈ p := by
      rcases List.mem_cons.mp hv with eq | h
      · exact False.elim (hu (eq ▸ hB))
      · exact h
    obtain ⟨a,i,q,hi,ha,eq⟩ := ih ⟨v,hv',hB⟩
    exact ⟨u :: a,i,q,hi,by simpa [hu] using ha, by rw [eq]; rfl⟩

section
omit [DecidableEq ι]
/-- A simple path that has just left the block must stay in the branch
of its last block vertex, since it cannot revisit that vertex. -/
private theorem stays (P : Attachments E V B U) {i a : ι} (hi : i ∈ B)
    {l : List ι} (ha : a ∈ U i) (avoid : i ∉ (a :: l)) (walk : Simple E V (a :: l)) :
    ∀ x ∈ (a :: l), x ∈ U i := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons b l ih =>
    have hb : b ∈ U i := by
      have e := (List.isChain_cons_cons.mp walk.2.2).1
      rcases P.contact i hi a ha b (walk.1 b (by simp)) e with hb | he
      · exact hb
      · exact False.elim (avoid (by simp [he]))
    have tail : Simple E V (b :: l) := simple_right (p := [a]) walk
    have rest := ih hb (by intro h; exact avoid (List.mem_cons_of_mem _ h)) tail
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact rest x hx

private theorem first_out (P : Attachments E V B U)
    (sym : ∀ {i j}, E i j → E j i) {i a : ι} {l : List ι} (hi : i ∈ B)
    (ha : a ∉ B) (walk : Simple E V (i :: a :: l)) :
    ∀ x ∈ (a :: l), x ∈ U i := by
  obtain ⟨j,hj,haj⟩ := P.cover a (walk.1 a (by simp)) ha
  have e := sym (List.isChain_cons_cons.mp walk.2.2).1
  rcases P.contact j hj a haj i (P.inside hi) e with hij | hij
  · exact False.elim (P.exterior j hj i hij hi)
  subst j
  exact stays P hi haj (List.nodup_cons.mp walk.2.1).1 (simple_right (p := [i]) walk)

private theorem outer_arm (P : Attachments E V B U)
    (sym : ∀ {i j}, E i j → E j i) {i : ι} {a : List ι} (hi : i ∈ B)
    (ha : ∀ v ∈ a, v ∉ B) (walk : Simple E V (i :: a)) :
    IsArm E (U i) i a := by
  refine ⟨?_, walk.2⟩
  cases a with
  | nil => simp
  | cons x l => exact first_out P sym hi (ha x (by simp)) walk

private theorem inside_route (P : Attachments E V B U)
    (sym : ∀ {i j}, E i j → E j i) {i j : ι} {w : List ι} (hi : i ∈ B)
    (hj : j ∈ B) (walk : Simple E V (i :: (w ++ [j]))) :
    ∀ v ∈ w, v ∈ B := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    have ha : a ∈ B := by
      by_contra hn
      have stay := first_out P sym (l := w ++ [j]) hi hn walk
      exact P.exterior i hi j (stay j (by simp)) hj
    have rest := ih (i := a) ha (simple_right (p := [i]) walk)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact rest x hx

end

theorem split_of_meeting (H : BlockBounds E B U h d) (P : Attachments E V B U)
    {p : List ι} (hp : p ∈ paths8 E V) (meet : ∃ v ∈ p, v ∈ B) :
    Split E B U p := by
  obtain ⟨hl, hw⟩ := mem_paths8.mp hp
  obtain ⟨a,i,q,hi,ha,rfl⟩ := first_hit B p meet
  have walk : Simple E V (a ++ i :: q) := hw
  have left : Simple E V (a ++ [i]) :=
    simple_left (q := q) (by simpa using walk)
  have ai : IsArm E (U i) i a.reverse := by
    apply outer_arm P H.symm hi
    · simpa using ha
    · simpa using simple_reverse H.symm left
  have tail : Simple E V (i :: q) := simple_right walk
  have hit : ∃ v ∈ q, v ∈ B := by
    by_contra hn
    have outside : ∀ v ∈ q, v ∉ B := fun v hv hB => hn ⟨v,hv,hB⟩
    have al := H.armMax i hi _ ai
    have ar := H.armMax i hi _ (outer_arm P H.symm hi outside tail)
    have ht := H.height i hi
    simp only [List.length_append, List.length_reverse, List.length_cons] at hl al
    omega
  obtain ⟨c,j,w,hj,hc,he⟩ := first_hit B q.reverse (by simpa using hit)
  have eq : q = w.reverse ++ j :: c.reverse := by
    simpa using congrArg List.reverse he
  subst q
  have internal : Simple E V (i :: (w.reverse ++ [j])) :=
    simple_left (q := c.reverse) (by simpa using tail)
  have hne : i ≠ j := by
    intro heq
    exact (List.nodup_cons.mp internal.2.1).1 (by simp [heq])
  have target : Simple E V (j :: c.reverse) :=
    simple_right (p := i :: w.reverse) tail
  have aj := outer_arm P H.symm hj (a := c.reverse) (by simpa using hc) target
  refine ⟨i,hi,j,hj,hne,a.reverse,c.reverse,w.reverse,ai,aj,?_,by simp⟩
  exact mem_routes.mpr ⟨by simp, inside_route P H.symm hi hj internal, internal.2⟩

/-- The exterior partition and the fact that every eight-vertex path hits
the selected block suffice to obtain the decomposition and mass comparison. -/
theorem central_from_attachments (H : BlockBounds E B U h d)
    (P : Attachments E V B U) (meet : ∀ p ∈ paths8 E V, ∃ v ∈ p, v ∈ B) :
    ((paths8 E V).card : ℝ) / 2 ≤ (V.card : ℝ)^4 / 6 :=
  central_bound H (attachment_mass P) fun p hp => split_of_meeting H P hp (meet p hp)

#print axioms central_from_attachments

/-! The length comparison and the block intersection property. -/

omit [DecidableEq ι] in
private theorem glue {a c : List ι} {i : ι}
    (left : Simple E V (a ++ [i])) (right : Simple E V (i :: c))
    (sep : ∀ x ∈ a, x ∉ (i :: c)) :
    Simple E V (a ++ (i :: c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact left.1 x (List.mem_append_left _ hx)
    · exact right.1 x hx
  · apply List.nodup_append.mpr
    refine ⟨(List.nodup_append.mp left.2.1).1, right.2.1, ?_⟩
    intro x hx y hy he
    exact sep x hx (he.symm ▸ hy)
  · have hc := List.IsChain.append_overlap (l₁ := a) (l₂ := [i]) (l₃ := c)
      left.2.2 right.2.2 (by simp)
    simpa using hc

/-- Every maximum length has a witnessing route. -/
structure Attained (E : ι → ι → Prop) (B : Finset ι)
    (T : ι → Finset ι) (h : ι → ℕ) (d : ι → ι → ℕ) : Prop where
  arm : ∀ i ∈ B, (arms E (T i) i (h i)).Nonempty
  route : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → (routes E B i j (d i j)).Nonempty

omit [DecidableEq ι] in
private theorem simple_arm (P : Attachments E V B U)
    {i : ι} {a : List ι} (hi : i ∈ B) (ha : IsArm E (U i) i a) :
    Simple E V (i :: a) := by
  refine ⟨?_, ha.2⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact P.inside hi
  · exact P.region i hi (ha.1 v hv)

theorem compatible_of_no_long_path (H : LocalBounds E B U h d)
    (P : Attachments E V B U) (A : Attained E B U h d)
    (short : ∀ p : List ι, Simple E V p → p.length ≤ 8) :
    BlockBounds E B U h d := by
  refine ⟨H, ?_⟩
  intro i hi j hj hne
  obtain ⟨a, ha⟩ := A.arm i hi
  obtain ⟨c, hc⟩ := A.arm j hj
  obtain ⟨w, hw⟩ := A.route i hi j hj hne
  obtain ⟨hla, ha⟩ := mem_arms.mp ha
  obtain ⟨hlc, hc⟩ := mem_arms.mp hc
  obtain ⟨hlw, hm, hn, he⟩ := mem_routes.mp hw
  have left : Simple E V (a.reverse ++ [i]) := by
    simpa using simple_reverse H.symm (simple_arm P hi ha)
  have inside : ∀ v ∈ i :: w, v ∈ B := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hi
    · exact hm v hv
  have core : Simple E V ((i :: w) ++ [j]) := by
    refine ⟨?_, hn, he⟩
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact P.inside (inside v hv)
    · rw [List.mem_singleton.mp hv]
      exact P.inside hj
  have right : Simple E V ((i :: w) ++ (j :: c)) := by
    refine glue core (simple_arm P hj hc) ?_
    intro x hx he'
    rcases List.mem_cons.mp he' with h | h
    · exact (List.nodup_append.mp core.2.1).2.2 x hx j (by simp) h
    · exact P.exterior j hj x (hc.1 x h) (inside x hx)
  have full : Simple E V (a.reverse ++ (i :: (w ++ j :: c))) := by
    refine glue left right ?_
    intro x hx h'
    have hxi := ha.1 x (List.mem_reverse.mp hx)
    have out := P.exterior i hi x hxi
    change x ∈ (i :: w) ++ (j :: c) at h'
    rcases List.mem_append.mp h' with hw' | hc'
    · exact out (inside x hw')
    rcases List.mem_cons.mp hc' with heq | hx'
    · exact out (heq.symm ▸ hj)
    · exact disjoint_left.mp (P.separate i hi j hj hne) hxi (hc.1 x hx')
  have hl := short _ full
  have hd := (H.length i hi j hj hne).1
  simp only [List.length_append, List.length_reverse, List.length_cons] at hl
  omega

omit [DecidableEq ι] in
/-- Every vertex is reachable by a simple path from every other vertex. -/
def Connected (E : ι → ι → Prop) (V : Finset ι) : Prop :=
  ∀ i ∈ V, ∀ j ∈ V, ∃ l : List ι, Simple E V (i :: l) ∧ j ∈ (i :: l)

/-- In a connected graph no eight-vertex path can avoid a block whose
outgoing arms all have length at most three. -/
theorem meets_block (H : LocalBounds E B U h d) (P : Attachments E V B U)
    (conn : Connected E V) {p : List ι} (hp : p ∈ paths8 E V) :
    ∃ v ∈ p, v ∈ B := by
  obtain ⟨hl, hw⟩ := mem_paths8.mp hp
  have walk : Simple E V p := hw
  by_contra miss
  have away : ∀ v ∈ p, v ∉ B := fun v hv hv' => miss ⟨v,hv,hv'⟩
  have pos := H.size
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < B.card by omega)
  have hpne : ∃ v, v ∈ p := by cases p <;> simp_all
  obtain ⟨v, hv⟩ := hpne
  obtain ⟨l, hlw, hv'⟩ := conn k (P.inside hk) v (walk.1 v hv)
  have hit : ∃ u ∈ l, u ∈ p.toFinset := by
    refine ⟨v, ?_, List.mem_toFinset.mpr hv⟩
    rcases List.mem_cons.mp hv' with heq | hvl
    · exact False.elim (away v hv (heq.symm ▸ hk))
    · exact hvl
  obtain ⟨q,x,r,hx,hq,eq⟩ := first_hit p.toFinset l hit
  subst l
  have before : Simple E V ((k :: q) ++ [x]) :=
    simple_left (q := r) (by simpa using hlw)
  have dis : ∀ y ∈ k :: q, y ∉ p := by
    intro y hy hyn
    rcases List.mem_cons.mp hy with rfl | hy
    · exact away _ hyn hk
    · exact hq _ hy (List.mem_toFinset.mpr hyn)
  have blockHit : ∃ i ∈ (k :: q).reverse, i ∈ B := ⟨k, by simp, hk⟩
  obtain ⟨a,i,t,hi,ha,eq⟩ := first_hit B (k :: q).reverse blockHit
  have et : k :: q = t.reverse ++ (i :: a.reverse) := by
    simpa using congrArg List.reverse eq
  rw [et, List.append_assoc] at before
  rw [et] at dis
  have last : Simple E V ((i :: a.reverse) ++ [x]) := simple_right before
  have tail_bound (s : List ι) (hs : Simple E V (x :: s))
      (inc : ∀ y ∈ x :: s, y ∈ p) : s.length ≤ 2 := by
    have z : Simple E V ((i :: a.reverse) ++ x :: s) := by
      refine glue last hs ?_
      intro y hy hys
      exact dis _ (List.mem_append_right _ hy) (inc _ hys)
    have outside : ∀ y ∈ a.reverse ++ x :: s, y ∉ B := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact ha y (List.mem_reverse.mp hy)
      · exact away y (inc y hy)
    have arm := outer_arm P H.symm hi outside z
    have hsize := (H.armMax i hi _ arm).trans (H.height i hi)
    simp only [List.length_append, List.length_cons] at hsize
    omega
  obtain ⟨left,right,e⟩ := List.append_of_mem (List.mem_toFinset.mp hx)
  rw [e] at walk hl
  have hright := tail_bound right (simple_right walk) (by
    intro y hy
    rw [e]
    exact List.mem_append_right _ hy)
  have first : Simple E V (left ++ [x]) := simple_left (q := right) (by simpa using walk)
  have hleft := tail_bound left.reverse (by simpa using simple_reverse H.symm first) (by
    intro y hy
    rw [e]
    rcases List.mem_cons.mp hy with rfl | hy
    · simp
    · exact List.mem_append_left _ (List.mem_reverse.mp hy))
  simp only [List.length_reverse] at hleft
  simp only [List.length_append, List.length_cons] at hl
  omega

/-- A connected graph with no nine-vertex path and a central block subject
to the explicit local bounds has at most m^4/6 unoriented paths of order
eight. The existence of the central block and the longer internal route
estimates are separate combinatorial obligations. -/
theorem central_block (H : LocalBounds E B U h d) (P : Attachments E V B U)
    (A : Attained E B U h d) (conn : Connected E V)
    (short : ∀ p : List ι, Simple E V p → p.length ≤ 8) :
    ((paths8 E V).card : ℝ) / 2 ≤ (V.card : ℝ)^4 / 6 :=
  central_from_attachments (compatible_of_no_long_path H P A short) P
    fun _ hp => meets_block H P conn hp

#print axioms central_block

/-! Small blocks require no multiplicity or cycle hypotheses. -/

private theorem nodup_size {p : List ι} (mem : ∀ x ∈ p, x ∈ B) (nd : p.Nodup) :
    p.length ≤ B.card := by
  have sub : p.toFinset ⊆ B := fun x hx => mem x (List.mem_toFinset.mp hx)
  rw [← List.toFinset_card_of_nodup nd]
  exact card_le_card sub

private theorem no_six_small (small : B.card ≤ 5) : NoSix E B := by
  intro a b c d e f mem nd
  have bad := (nodup_size mem nd).trans small
  simp at bad

/-- In a block with at most five vertices, a route of length four is
determined by the first and last of its three intermediate vertices. -/
theorem routes_four_small (E : ι → ι → Prop) (small : B.card ≤ 5) {i j : ι}
    (hi : i ∈ B) (hj : j ∈ B) (hne : i ≠ j) :
    (routes E B i j 4).card ≤ (B.card-2)^2 := by
  let C := (B.erase i).erase j
  have hc : C.card = B.card-2 := by
    unfold C
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne,hj⟩),
      card_erase_of_mem hi]
    omega
  rw [← hc, pow_two, ← card_product]
  apply card_le_card_of_injOn (fun p : List ι => (p.headD i, p.getLastD j))
  · intro p hp
    obtain ⟨hl, hm, hn, _⟩ := mem_routes.mp hp
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
    change (a,c) ∈ C ×ˢ C
    simp [C] at hm hn ⊢
    grind
  · intro p hp q hq he
    obtain ⟨hl, hm, hn, _⟩ := mem_routes.mp hp
    obtain ⟨hl', hm', hn', _⟩ := mem_routes.mp hq
    obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
    obtain ⟨u,v,w,rfl⟩ := List.length_eq_three.mp hl'
    change (a,c) = (u,w) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    by_cases hb : b = v
    · simp [hb]
    have mem : ∀ x ∈ [i,a,b,c,j,v], x ∈ B := by
      simp at hm hm' ⊢
      grind
    have nd : [i,a,b,c,j,v].Nodup := by
      simp at hn hn' ⊢
      grind
    have bad := (nodup_size mem nd).trans small
    simp at bad

/-- For blocks of orders two through five, only the attachment partition,
the elementary height constraint and the meaning of maximum lengths are
needed. All route multiplicities are proved internally. -/
theorem central_small_block (P : Attachments E V B U) (A : Attained E B U h d)
    (conn : Connected E V) (short : ∀ p : List ι, Simple E V p → p.length ≤ 8)
    (sym : ∀ {i j}, E i j → E j i) (size : 2 ≤ B.card) (small : B.card ≤ 5)
    (height : ∀ i ∈ B, h i ≤ 3) (armMax : ∀ i ∈ B, HeightAtMost E (U i) i (h i))
    (routeMax : ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
      ∀ w : List ι, w ∈ routes E B i j (w.length+1) → w.length+1 ≤ d i j) :
    ((paths8 E V).card : ℝ) / 2 ≤ (V.card : ℝ)^4 / 6 := by
  have lengths (i : ι) (hi : i ∈ B) (j : ι) (hj : j ∈ B) (hne : i ≠ j) :
      1 ≤ d i j ∧ d i j ≤ 4 := by
    obtain ⟨w, hw⟩ := A.route i hi j hj hne
    obtain ⟨hl, hm, hn, he⟩ := mem_routes.mp hw
    have lower := routeMax i hi j hj hne w (mem_routes.mpr ⟨by simp, hm, hn, he⟩)
    have mem : ∀ x ∈ i :: (w ++ [j]), x ∈ B := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hi
      rcases List.mem_append.mp hx with hx | hx
      · exact hm x hx
      · rw [List.mem_singleton.mp hx]
        exact hj
    have upper := (nodup_size mem hn).trans small
    simp only [List.length_append, List.length_cons, List.length_nil] at upper
    omega
  have arithmetic : (B.card-2)^2 ≤ 2*B.card ∧ 2*B.card ≤ B.card^2 := by
    rcases (show B.card=2 ∨ B.card=3 ∨ B.card=4 ∨ B.card=5 by omega)
      with e | e | e | e <;> norm_num [e]
  have many (i : ι) (hi : i ∈ B) (j : ι) (hj : j ∈ B) (hne : i ≠ j)
      (hd : 4 ≤ d i j) : (routes E B i j (d i j)).card ≤ 2*B.card := by
    rw [Nat.le_antisymm (lengths i hi j hj hne).2 hd]
    exact (routes_four_small E small hi hj hne).trans arithmetic.1
  have localData : LocalBounds E B U h d := {
    size := size
    symm := sym
    noSix := no_six_small small
    height := height
    armMax := armMax
    length := fun i hi j hj hn => by
      have hlen := lengths i hi j hj hn
      omega
    routeMax := routeMax
    longRoutes := fun i hi j hj hn hd => (many i hi j hj hn hd).trans arithmetic.2
    longRoutesAtArm := fun i hi j hj hn hd _ => many i hi j hj hn hd }
  exact central_block localData P A conn short

#print axioms central_small_block


/-! It suffices to take the block of the middle edge. The proof only
needs that each half of a fixed path of order eight meets the block. -/
section
omit [DecidableEq ι]

private theorem avoid_region (P : Attachments E V B U)
    (sym : ∀ {i j}, E i j → E j i) {i : ι} (hi : i ∈ B)
    {s : List ι} (hs : Simple E V s) (avoid : i ∉ s) (hit : ∃ v ∈ s, v ∈ B) :
    ∀ x ∈ s, x ∉ U i := by
  intro x hx hu
  obtain ⟨l,r,he⟩ := List.append_of_mem hx
  subst s
  have t := stays P hi hu (l := r)
    (fun h => avoid (List.mem_append_right _ h)) (simple_right hs)
  have left : Simple E V (l ++ [x]) := simple_left (q := r) (by simpa using hs)
  have rev : Simple E V (x :: l.reverse) := by simpa using simple_reverse sym left
  have u := stays P hi hu (l := l.reverse) (by simpa using
    (show i ∉ l ∧ i ≠ x from by simp at avoid; exact ⟨avoid.1,avoid.2.1⟩).symm) rev
  obtain ⟨v,hv,hB⟩ := hit
  apply P.exterior i hi v _ hB
  rcases List.mem_append.mp hv with h|h
  · exact u v (by simp [h])
  · exact t v h

private theorem suffix_across {l r : List ι} {x : ι}
    (hr : 4 ≤ r.length) (reach : ∃ v ∈ r, v ∈ B)
    (walk : Simple E V (l ++ r)) (hx : x ∈ l) :
    ∃ s : List ι, Simple E V (x :: s) ∧ (∀ v ∈ s, v ∈ l ++ r) ∧
      4 ≤ s.length ∧ ∃ v ∈ s, v ∈ B := by
  obtain ⟨a,b,he⟩ := List.append_of_mem hx
  subst l
  simp only [List.append_assoc,List.cons_append] at walk
  obtain ⟨v,hv,hB⟩ := reach
  refine ⟨b ++ r,simple_right walk,?_,by simp; omega,v,List.mem_append_right _ hv,hB⟩
  intro y hy
  rw [List.append_assoc, List.cons_append]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)

private theorem long_direction (sym : ∀ {i j}, E i j → E j i)
    {l r : List ι} {x : ι} (hl : 4 ≤ l.length) (hr : 4 ≤ r.length)
    (hL : ∃ v ∈ l, v ∈ B) (hR : ∃ v ∈ r, v ∈ B)
    (walk : Simple E V (l ++ r)) (hx : x ∈ l ++ r) :
    ∃ s : List ι, Simple E V (x :: s) ∧ (∀ v ∈ s, v ∈ l ++ r) ∧
      4 ≤ s.length ∧ ∃ v ∈ s, v ∈ B := by
  rcases List.mem_append.mp hx with hx|hx
  · exact suffix_across hr hR walk hx
  have rev := simple_reverse sym walk
  rw [List.reverse_append] at rev
  obtain ⟨s,hs,inc,hn,meet⟩ := suffix_across
    (show 4 ≤ l.reverse.length by simpa using hl)
    (show ∃ v ∈ l.reverse, v ∈ B by simpa using hL) rev (List.mem_reverse.mpr hx)
  refine ⟨s,hs,?_,hn,meet⟩
  intro y hy
  apply List.mem_reverse.mp
  rw [List.reverse_append]
  exact inc y hy

end

theorem middle_height (P : Attachments E V B U)
    (sym : ∀ {i j}, E i j → E j i) (blockConn : Connected E B)
    (short : ∀ p : List ι, Simple E V p → p.length ≤ 8)
    {l r : List ι} (hl : 4 ≤ l.length) (hr : 4 ≤ r.length)
    (hL : ∃ v ∈ l, v ∈ B) (hR : ∃ v ∈ r, v ∈ B)
    (walk : Simple E V (l ++ r)) {i : ι} (hi : i ∈ B) :
    HeightAtMost E (U i) i 3 := by
  intro a ha
  have back : Simple E V (a.reverse ++ [i]) := by
    simpa using simple_reverse sym (simple_arm P hi ha)
  obtain ⟨v,hv,hB⟩ := hL
  obtain ⟨t,wt,ht⟩ := blockConn i hi v hB
  have full : Simple E V (a.reverse ++ (i :: t)) := by
    apply glue back ⟨fun y hy => P.inside (wt.1 _ hy), wt.2⟩
    intro y hy hyt
    exact P.exterior i hi y (ha.1 y (List.mem_reverse.mp hy)) (wt.1 y hyt)
  obtain ⟨q,x,z,hx,before,eq⟩ := first_hit (l ++ r).toFinset (i :: t)
    ⟨v,ht,List.mem_toFinset.mpr (List.mem_append_left _ hv)⟩
  have mem := List.mem_toFinset.mp hx
  obtain ⟨s,ws,inc,len,meet⟩ := long_direction sym hl hr ⟨v,hv,hB⟩ hR walk mem
  have left : Simple E V ((a.reverse ++ q) ++ [x]) := by
    rw [eq] at full
    apply simple_left (q := z)
    simpa using full
  have ix : i ∈ q ++ [x] := by
    cases q with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      simp [eq.1]
    | cons b q =>
      simp only [List.cons_append,List.cons.injEq] at eq
      simp [eq.1]
  have no_i : i ∉ s := by
    intro h
    rcases List.mem_append.mp ix with hq|he
    · exact before i hq (List.mem_toFinset.mpr (inc i h))
    · exact (List.nodup_cons.mp ws.2.1).1 ((List.mem_singleton.mp he) ▸ h)
  have miss := avoid_region P sym hi (simple_right (p := [x]) ws) no_i meet
  have step : Simple E V ((a.reverse ++ q) ++ (x :: s)) := by
    apply glue left ws
    intro y hy hys
    rcases List.mem_cons.mp hys with h|h
    · exact (List.nodup_append.mp left.2.1).2.2 y hy x (by simp) h
    · rcases List.mem_append.mp hy with hy|hy
      · exact miss y h (ha.1 y (List.mem_reverse.mp hy))
      · exact before y hy (List.mem_toFinset.mpr (inc y h))
  have small := short _ step
  simp only [List.length_append,List.length_reverse,List.length_cons] at small
  omega

#print axioms middle_height

end
end Central
