import Std

/-! Local obstructions for a fixed longest cycle, including the
cases with a nontrivial exterior component. Distinct natural numbers
represent distinct vertices. The relation E below is undirected.
A witness has nine distinct vertices in a row or closes to a cycle
strictly longer than the rim. -/
namespace Obstructions

abbrev Edges := List (Nat × Nat)
abbrev Case := Edges × List Nat

def rim (k : Nat) : Edges := (List.range k).map fun i => (i,(i+1)%k)

def edge (s : Edges) (a b : Nat) : Bool := s.contains (a,b) || s.contains (b,a)

def trace (E : Nat → Nat → Bool) : List Nat → Bool
  | i::j::l => E i j && trace E (j::l)
  | _ => true

def forbidden (k : Nat) (E : Nat → Nat → Bool) (w : List Nat) : Bool :=
  decide w.Nodup && trace E w &&
  (w.length == 9 || (k < w.length && E (w.headD 0) (w.getLast?.getD 0)))

def checked (k : Nat) (r : Case) := forbidden k (edge (rim k ++ r.1)) r.2

def includes (E : Nat → Nat → Bool) (s : Edges) : Prop :=
  ∀ a b, (a,b) ∈ s → E a b = true

private theorem mono {E F : Nat → Nat → Bool}
    (h : ∀ a b, E a b = true → F a b = true) (w : List Nat) :
    trace E w = true → trace F w = true := by
  induction w with
  | nil => exact id
  | cons i l ih =>
    cases l with
    | nil => exact id
    | cons j l =>
      simp only [trace,Bool.and_eq_true]
      exact fun ⟨e,q⟩ => ⟨h i j e,ih q⟩

theorem excluded {E : Nat → Nat → Bool} {k : Nat} {tests : List Case}
    (sym : ∀ i j, E i j = true → E j i = true)
    (base : includes E (rim k)) (safe : ∀ w, forbidden k E w = false)
    (ok : tests.all (checked k) = true) {r : Case} (hr : r ∈ tests) :
    ¬ includes E r.1 := by
  intro inc
  have lift (a b : Nat) (e : edge (rim k ++ r.1) a b = true) : E a b = true := by
    simp only [edge,Bool.or_eq_true,List.contains_iff_mem,List.mem_append] at e
    rcases e with (h|h)|(h|h)
    · exact base a b h
    · exact inc a b h
    · exact sym _ _ (base b a h)
    · exact sym _ _ (inc b a h)
  have failure := List.all_eq_true.mp ok r hr
  have f : forbidden k E r.2 = true := by
    simp only [checked,forbidden,Bool.and_eq_true,Bool.or_eq_true] at failure ⊢
    obtain ⟨⟨nd,w⟩,stop⟩ := failure
    refine ⟨⟨nd, mono lift _ w⟩,?_⟩
    rcases stop with len|⟨len,close⟩
    · exact .inl len
    · exact .inr ⟨len,lift _ _ close⟩
  rw [safe] at f
  contradiction

/-- A spanning core path with an exterior two-edge arm at one
end and a contact at the other. The contact is the arm base,
the tip, or a fresh vertex. -/
def obstruct6 (extra : Edges) (a b : Nat) (w : List Nat) : List Case :=
  let arms := extra ++ [(a,6),(6,7)]
  [(arms ++ [(b,6)], 6::w), (arms ++ [(b,7)], 7::6::w),
   (arms ++ [(b,8)], 7::6::w ++ [8])]

/-- Consecutive contacts, the two routes from the chord 13,
and the two ways in which different arms at 0 and 2 fail. -/
def near6 : List Case :=
  obstruct6 [] 0 1 [0,5,4,3,2,1] ++
  obstruct6 [(1,3)] 0 2 [0,5,4,3,1,2] ++
  obstruct6 [(1,3)] 4 2 [4,5,0,1,3,2] ++
  [([(0,6),(6,7),(7,2)], [7,6,0,5,4,3,2]),
   ([(0,6),(6,7),(2,8),(8,9)], [7,6,0,5,4,3,2,8,9])]

/-- With opposite contacts, a cross chord supplies a core route of
length at least four. A bridge gives a longer cycle, disjoint arms
give a forbidden path. -/
def across (c : Nat × Nat) (w : List Nat) : List Case :=
  [([c,(0,6),(6,7),(7,3)], 7::6::w),
   ([c,(0,6),(6,7),(3,8),(8,9)], (7::6::w ++ [8,9]).take 9)]

def far6 : List Case :=
  across (1,5) [0,1,5,4,3] ++ across (1,4) [0,5,4,1,2,3] ++
  across (2,4) [0,1,2,4,3] ++ across (2,5) [0,1,2,5,4,3]

/-- Seven-cycle with three contacts at 0,2,4. The spanning route
between two contacts has either a common neighbor or two different
neighbors outside the rim. -/
def obstruct7 (c : Nat × Nat) (a b : Nat) (w : List Nat) : List Case :=
  [([c,(a,7),(b,7)], 7::w), ([c,(a,7),(b,8)], 7::w ++ [8])]

def chords7 : List Case :=
  obstruct7 (1,3) 0 2 [0,6,5,4,3,1,2] ++
  obstruct7 (1,5) 0 4 [0,6,5,1,2,3,4] ++
  obstruct7 (1,6) 0 2 [0,1,6,5,4,3,2] ++
  obstruct7 (3,5) 2 4 [2,1,0,6,5,3,4] ++
  obstruct7 (3,6) 0 4 [0,1,2,3,6,5,4]

theorem near_checked : near6.all (checked 6) = true := by decide
theorem far_checked : far6.all (checked 6) = true := by decide
theorem chords_checked : chords7.all (checked 7) = true := by decide

#print axioms excluded
#print axioms near_checked
#print axioms far_checked
#print axioms chords_checked
end Obstructions
