import Std

/-! Route multiplicities in the two large-block completions.

The core is either a clique on X,Y,F,G = 0,1,2,3 or a triangle
on X,Y,Z = 0,1,2. The independent classes P (4) and Q (5) see
exactly XY and XZ, respectively. Only the triangle case uses Q.

The ends are fixed vertices. Internally, a representative of P
requires both X and Y as its neighbors, so P may occur internally
at most once. The same applies to Q. Their available counts p,q
exclude the fixed endpoints. Two ends in the same class are allowed.
A route here is oriented from the first fixed end to the second.
-/
namespace BlockRoutes

def core (two : Bool) : List Nat := if two then [0,1,2] else [0,1,2,3]
def labels (two : Bool) := core two ++ (if two then [4,5] else [4])

def adjacent (a b : Nat) : Bool :=
  let i := min a b
  let j := max a b
  i != j && (j < 4 || (j == 4 && (i == 0 || i == 1)) ||
    (j == 5 && (i == 0 || i == 2)))

def middle (two : Bool) (a b : Nat) : List Nat :=
  (labels two).filter (fun i => i ≥ 4 || (i != a && i != b))

def valid (two : Bool) (a b : Nat) : Bool :=
  (labels two).contains a && (labels two).contains b && (a != b || a ≥ 4)

def flag (i : Nat) : Nat := if i == 4 then 1 else if i == 5 then 2 else 0

/-- Each output entry records the variables used along one route.
k is the number of internal positions still to fill. -/
def fill (b : Nat) : Nat → Nat → List Nat → List Nat
  | 0, a, _ => if adjacent a b then [0] else []
  | k+1, a, free => free.flatMap fun i =>
      if adjacent a i then
        (fill b k i (free.erase i)).map fun n => flag i + n
      else []

def codes (two : Bool) (a b d : Nat) := fill b (d-1) a (middle two a b)

def test (two : Bool) (a b d : Nat) : Bool :=
  let w := codes two a b d
  let mixed := if two && a != 0 && b != 0 then 1 else 0
  w.count 0 ≤ 4 && w.count 1 ≤ 2 && w.count 2 ≤ 2 && w.count 3 ≤ mixed &&
  w.all (fun i => i < 4) && (d < 7 || w.isEmpty) &&
  (two || (w.count 2 == 0 && (d < 6 || w.isEmpty)))

def check (two : Bool) := (labels two).all fun a =>
  (labels two).all fun b =>
    !(valid two a b) || [4,5,6,7,8].all fun d => test two a b d

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem checked (two : Bool) : check two = true := by cases two <;> decide

theorem limits (two : Bool) {a b d : Nat}
    (h : valid two a b = true) (hd : 4 ≤ d) (he : d ≤ 8) :
    test two a b d = true := by
  have hp := h
  simp only [valid,Bool.and_eq_true,List.contains_iff_mem] at hp
  have ha := List.all_eq_true.mp (checked two) a hp.1.1
  have hb := List.all_eq_true.mp ha b hp.1.2
  simp only [h, Bool.not_true, Bool.false_or] at hb
  apply List.all_eq_true.mp hb d
  simp only [List.mem_cons,List.not_mem_nil]
  omega

def value (w : List Nat) (p q : Nat) :=
  w.count 0 + w.count 1 * p + w.count 2 * q + w.count 3 * (p*q)

theorem estimate (two : Bool) {a b d : Nat}
    (h : valid two a b = true) (hd : 4 ≤ d) (he : d ≤ 8)
    (p q : Nat) :
    let w := codes two a b d
    value w p q ≤ (3 + p + q)^2 ∧
    ((two = false ∨ a = 0 ∨ b = 0) → value w p q ≤ 2 * (3 + p + q)) ∧
    (7 ≤ d → w = []) := by
  have hr := limits two h hd he
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.isEmpty_iff] at hr
  obtain ⟨⟨⟨⟨⟨⟨e0,e1⟩,e2⟩,e3⟩,_⟩,len⟩,_⟩ := hr
  have l1 := Nat.mul_le_mul_right p e1
  have l2 := Nat.mul_le_mul_right q e2
  have l3 := Nat.mul_le_mul_right (p*q) e3
  have mass : (3+p+q)^2 = 9+6*p+6*q+p*p+q*q+2*(p*q) := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_comm q p]
    omega
  dsimp only [value]
  refine ⟨?_,?_,?_⟩
  · split at l3 <;> omega
  · intro hm
    have hz : ¬ ((two = true ∧ (a != 0) = true) ∧ (b != 0) = true) := by
      rcases hm with hm|hm|hm <;> simp [hm]
    rw [ite_eq_right hz, Nat.zero_mul] at l3
    omega
  · intro h7
    exact len.resolve_left (by omega)

#print axioms limits
#print axioms estimate
end BlockRoutes
