import Std

/-!
Strict temporal cycles and exploration in connected snapshots.

Main results
* `edge_bridge` and `edgewise` characterize bridge cuts for individual edges.
* `chronological_rigidity` gives a second derivation of the static tree regime.
* `chronological_decision` proves that exploration is equivalent to acceptance
  by the bounded predecessor recurrence or the distance test. The implementation
  and resource analysis are external to this development.
* `Sharp.sharp` gives examples on n vertices in n slots for every n at least four.

The only dependency is the Lean standard library. Vertices are indexed by
`Fin n` and time slots by `Fin L`, both starting at zero. The key step
applies to an edge lying on no strict temporal cycle when n ≤ L. Each
occurrence determines a later one in cyclic order whose bridge cut has
size exactly the elapsed number of rounds. Recovering the first occurrence
from this size turns the correspondence into a bijection.
-/
namespace Temporal

variable {n L : Nat}

abbrev Snapshot (n : Nat) := Fin n → Fin n → Prop

def Connected (G : Snapshot n) : Prop :=
  ∀ A : Fin n → Prop, (∃ i, A i) → (∃ j, ¬ A j) → ∃ i j, A i ∧ ¬ A j ∧ G i j

def Simple (G : Snapshot n) : Prop :=
  (∀ i, ¬ G i i) ∧ (∀ i j, G i j → G j i)

/-- A bridge certified by its cut, with the first vertex inside. -/
structure Cut (G : Snapshot n) (x y : Fin n) (A : Fin n → Prop) : Prop where
  inside : A x
  outside : ¬ A y
  unique : ∀ i j, A i → ¬ A j → G i j → i = x ∧ j = y

theorem Cut.compl {G : Snapshot n} (hs : Simple G) {x y : Fin n}
    {A : Fin n → Prop} (h : Cut G x y A) : Cut G y x (fun v => ¬ A v) := by
  classical
  refine ⟨h.outside, fun hn => hn h.inside, ?_⟩
  intro i j hi hj he
  exact (h.unique j i (Classical.byContradiction hj) hi (hs.2 i j he)).symm

theorem Cut.subset {G : Snapshot n} (hs : Simple G) (hc : Connected G) {x y : Fin n}
    {A B : Fin n → Prop} (ha : Cut G x y A) (hb : Cut G x y B) :
    ∀ i, A i → B i := by
  classical
  intro k hk
  by_cases h : B k
  · exact h
  obtain ⟨i, j, ⟨hi, hi'⟩, hj, he⟩ :=
    hc (fun v => A v ∧ ¬ B v) ⟨k, hk, h⟩ ⟨y, fun p => ha.outside p.1⟩
  by_cases hj' : A j
  · have hb' : B j := Classical.byContradiction (fun h' => hj ⟨hj', h'⟩)
    have hiy := (hb.unique j i hb' hi' (hs.2 i j he)).2
    exact False.elim (ha.outside (hiy ▸ hi))
  · have hix := (ha.unique i j hi hj' he).1
    exact False.elim (hi' (hix.symm ▸ hb.inside))

theorem Cut.equal {G : Snapshot n} (hs : Simple G) (hc : Connected G) {x y : Fin n}
    {A B : Fin n → Prop} (ha : Cut G x y A) (hb : Cut G x y B) : A = B := by
  exact funext fun i => propext ⟨ha.subset hs hc hb i, hb.subset hs hc ha i⟩

/- Counting subsets of the finite vertex set. -/
open scoped Classical

noncomputable def members (A : Fin n → Prop) :=
  (List.finRange n).filter (fun i => decide (A i))

noncomputable def size (A : Fin n → Prop) := (members A).length

theorem in_members {A : Fin n → Prop} {i : Fin n} : i ∈ members A ↔ A i := by
  simp [members, List.mem_finRange]

theorem members_nodup (A : Fin n → Prop) : (members A).Nodup :=
  (List.nodup_finRange n).sublist List.filter_sublist

theorem size_mono {A B : Fin n → Prop} (h : ∀ i, A i → B i) : size A ≤ size B :=
  (members_nodup A).length_le_of_subset (fun {i} hi =>
    in_members.mpr (h i (in_members.mp hi)))

theorem size_strict {A B : Fin n → Prop} (h : ∀ i, A i → B i)
    (i : Fin n) (ha : ¬ A i) (hb : B i) : size A < size B := by
  have hn : (i :: members A).Nodup :=
    List.nodup_cons.mpr ⟨fun hi => ha (in_members.mp hi), members_nodup A⟩
  have hsub : i :: members A ⊆ members B := by
    intro j hj
    rcases List.mem_cons.mp hj with heq | hmem
    · exact in_members.mpr (heq.symm ▸ hb)
    · exact in_members.mpr (h j (in_members.mp hmem))
  exact hn.length_le_of_subset hsub

theorem size_all : size (fun _ : Fin n => True) = n := by
  have alltrue (s : List (Fin n)) : s.filter (fun _ => true) = s := by
    induction s <;> simp_all
  simp [size, members, alltrue]

theorem size_compl (A : Fin n → Prop) : size A + size (fun i => ¬ A i) = n := by
  have part (s : List (Fin n)) :
      (s.filter (fun i => decide (A i))).length +
        (s.filter (fun i => decide (¬ A i))).length = s.length := by
    induction s with
    | nil => rfl
    | cons x s ih =>
        by_cases hx : A x <;> simp [hx] at * <;> omega
  simpa [size, members] using part (List.finRange n)

/-- An everywhere-defined relation on a finite set with at most one
predecessor per point must also have at least one predecessor per point. -/
theorem onto {E : Fin L → Prop} (R : Fin L → Fin L → Prop)
    (hex : ∀ i, E i → ∃ t, E t ∧ R i t)
    (hinj : ∀ i j t, R i t → R j t → i = j) (t : Fin L) (ht : E t) :
    ∃ i, E i ∧ R i t := by
  have image (s : List (Fin L)) (hs : s.Nodup) (he : ∀ i ∈ s, E i) :
      ∃ q : List (Fin L), q.Nodup ∧ q.length = s.length ∧
        ∀ v ∈ q, E v ∧ ∃ i ∈ s, R i v := by
    induction s with
    | nil => exact ⟨[], by simp⟩
    | cons i s ih =>
        obtain ⟨hi,hs'⟩ := List.nodup_cons.mp hs
        obtain ⟨q,hq,hsize,hrel⟩ :=
          ih hs' (fun j hj => he j (List.mem_cons_of_mem _ hj))
        obtain ⟨u,hu,hr⟩ := hex i (he i (by simp))
        have huq : u ∉ q := by
          intro h
          obtain ⟨j,hj,hj'⟩ := (hrel u h).2
          exact hi ((hinj i j u hr hj').symm ▸ hj)
        refine ⟨u :: q, List.nodup_cons.mpr ⟨huq,hq⟩, by simp [hsize], ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with h | h
        · subst v
          exact ⟨hu, i, by simp, hr⟩
        · obtain ⟨hv',j,hj,hj'⟩ := hrel v h
          exact ⟨hv',j,List.mem_cons_of_mem _ hj,hj'⟩
  obtain ⟨q,hq,hsize,hrel⟩ :=
    image (members E) (members_nodup E) (fun _ hi => in_members.mp hi)
  by_cases h : t ∈ q
  · obtain ⟨i,hi,hr⟩ := (hrel t h).2
    exact ⟨i,in_members.mp hi,hr⟩
  · have hn := List.nodup_cons.mpr (And.intro h hq)
    have hsub : t :: q ⊆ members E := by
      intro v hv
      rcases List.mem_cons.mp hv with h' | h'
      · exact in_members.mpr (h'.symm ▸ ht)
      · exact in_members.mpr (hrel v h').1
    have := hn.length_le_of_subset hsub
    simp [hsize] at this
    omega

/-- A reached-set size starting positive, ending at most the last index,
and never decreasing, must stall at a round equal to its current size. -/
theorem critical_stall {m : Nat} (s : Nat → Nat) (hs : 0 < s 0)
    (hmono : ∀ i, i < m → s i ≤ s (i+1)) (h : s m ≤ m) :
    ∃ t, t < m ∧ s t = t+1 ∧ s (t+1) = t+1 := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hsmall : s m ≤ m
      · obtain ⟨t, hlt, h1, h2⟩ := ih (fun i hi => hmono i (by omega)) hsmall
        exact ⟨t, by omega, h1, h2⟩
      · have hlast := hmono m (by omega)
        exact ⟨m, by omega, by omega, by omega⟩

/-- The order on the circle, starting just after time i in the chosen
direction. The closing edge is used at i. -/
def slot (i : Fin L) (forward : Bool) (k : Nat) : Fin L :=
  ⟨(if forward then i.val + k else i.val + L - k) % L,
    Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem slot_cw (i : Fin L) (a : Nat) (ha : a ≤ L) :
    (slot i true a).val = i.val + a ∨ (slot i true a).val + L = i.val + a := by
  simp only [slot, ite_true]
  by_cases h : i.val + a < L
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem slot_ccw (i : Fin L) (a : Nat) (ha : a ≤ L) :
    (slot i false a).val + a = i.val ∨ (slot i false a).val + a = i.val + L := by
  simp only [slot, Bool.false_eq_true, ite_false]
  by_cases h : i.val + L - a < L
  · right
    rw [Nat.mod_eq_of_lt h]
    omega
  · left
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem slot_injective (i j : Fin L) (d : Bool) (a : Nat) (ha : a ≤ L)
    (he : slot i d a = slot j d a) : i = j := by
  apply Fin.ext
  cases d
  · have := slot_ccw i a ha
    have := slot_ccw j a ha
    omega
  · have := slot_cw i a ha
    have := slot_cw j a ha
    omega

theorem slot_pair (i j : Fin L) (a b : Nat) (h : a+b ≤ L)
    (he : slot i true a = slot j false b) : j = slot i true (a+b) := by
  apply Fin.ext
  have := slot_cw i a (by omega)
  have := slot_ccw j b (by omega)
  have := slot_cw i (a+b) h
  omega

/-- A path in the first k rounds of H. Its visited list is in reverse
order. A step is permitted only to a new vertex. Waiting uses up a round. -/
inductive Path (H : Nat → Snapshot n) (x : Fin n) :
    Nat → Fin n → List (Fin n) → Prop where
  | start : Path H x 0 x [x]
  | wait {k u p} : Path H x k u p → Path H x (k+1) u p
  | move {k u v p} : Path H x k u p → H (k+1) u v → v ∉ p →
      Path H x (k+1) v (v :: p)

/-- A strict temporal cycle written from a distinguished edge yx, with the
remaining moves read cyclically in either direction. A path on at least
three distinct vertices excludes a reversal of a single edge. -/
def Cycle (g : Fin L → Snapshot n) : Prop :=
  ∃ (i : Fin L) (x y : Fin n) (d : Bool) (p : List (Fin n)),
    g i x y ∧ Path (fun k => g (slot i d k)) x (L-1) y p ∧ 3 ≤ p.length

/-- Reachability when the unordered pair xy is deleted in every round. -/
def flood (H : Nat → Snapshot n) (x y : Fin n) : Nat → Fin n → Prop
  | 0, v => v = x
  | k+1, v => flood H x y k v ∨ ∃ u, flood H x y k u ∧ H (k+1) u v ∧
        ¬ (u = x ∧ v = y) ∧ ¬ (u = y ∧ v = x)

variable {H : Nat → Snapshot n} {x y : Fin n}

theorem flood_mono {k l : Nat} (h : k ≤ l) {v : Fin n} :
    flood H x y k v → flood H x y l v := by
  induction h with
  | refl => exact fun hv => hv
  | step _ ih => exact fun hv => Or.inl (ih hv)

theorem flood_source (H : Nat → Snapshot n) (x y : Fin n) (k : Nat) :
    flood H x y k x := flood_mono (Nat.zero_le k) rfl

/-- Remember a simple path to each reached vertex by keeping its first
arrival. The length conditions distinguish the start and the target. -/
theorem flood_path {k : Nat} {v : Fin n} (hne : x ≠ y) (hv : flood H x y k v) :
    ∃ p, Path H x k v p ∧ (∀ w ∈ p, flood H x y k w) ∧ 1 ≤ p.length ∧
      (v ≠ x → 2 ≤ p.length) ∧ (v = y → 3 ≤ p.length) := by
  induction k generalizing v with
  | zero =>
      change v = x at hv
      subst v
      refine ⟨[x], Path.start, ?_, by simp, by simp, ?_⟩
      · intro w hw
        exact List.mem_singleton.mp hw
      · intro h
        exact False.elim (hne h)
  | succ k ih =>
      by_cases hp : flood H x y k v
      · obtain ⟨p,hp',hw,h1,h2,h3⟩ := ih hp
        exact ⟨p,hp'.wait,fun w h => Or.inl (hw w h),h1,h2,h3⟩
      · obtain ⟨u,hu,he,hxy,_⟩ := Or.resolve_left hv hp
        obtain ⟨p,hp',hw,h1,h2,_⟩ := ih hu
        have hnew : v ∉ p := fun h => hp (hw v h)
        refine ⟨v :: p,hp'.move he hnew,?_,by simp,?_,?_⟩
        · intro w h
          rcases List.mem_cons.mp h with h | h
          · exact h.symm ▸ hv
          · exact Or.inl (hw w h)
        · intro _
          exact Nat.succ_le_succ h1
        · intro hvy
          exact Nat.succ_le_succ (h2 (fun hux => hxy ⟨hux,hvy⟩))

theorem flood_stall (H : Nat → Snapshot n) (x y : Fin n)
    (hc : ∀ a, Connected (H a)) (hstop : ¬ flood H x y (n-1) y) :
    ∃ a A, 0 < a ∧ a ≤ n-1 ∧ size A = a ∧ H a x y ∧ Cut (H a) x y A ∧
       A = flood H x y (a-1) := by
  let R := flood H x y
  have pos : 0 < size (R 0) := by
    have hm : x ∈ members (R 0) := in_members.mpr (flood_source H x y 0)
    exact List.length_pos_of_mem hm
  have mono : ∀ k, k < n-1 → size (R k) ≤ size (R (k+1)) :=
    fun k _ => size_mono (fun _ => flood_mono (Nat.le_succ k))
  have small : size (R (n-1)) ≤ n-1 := by
    have h := size_strict (A := R (n-1)) (B := fun _ => True)
      (fun _ _ => trivial) y hstop trivial
    rw [size_all] at h
    omega
  obtain ⟨k,hk,h1,h2⟩ := critical_stall (fun k => size (R k)) pos mono small
  have hout : ¬ R k y := fun h => hstop (flood_mono (Nat.le_of_lt hk) h)
  have cut : Cut (H (k+1)) x y (R k) := by
    refine ⟨flood_source H x y k, hout, ?_⟩
    intro i j hi hj he
    by_cases h : i = x ∧ j = y
    · exact h
    have h' : ¬ (i = y ∧ j = x) := fun h' => hout (h'.1 ▸ hi)
    have hnew : R (k+1) j := Or.inr ⟨i,hi,he,h,h'⟩
    have hlt : size (R k) < size (R (k+1)) :=
      size_strict (fun _ => flood_mono (Nat.le_succ k)) j hj hnew
    omega
  obtain ⟨i,j,hi,hj,he⟩ := hc (k+1) (R k) ⟨x,cut.inside⟩ ⟨y,cut.outside⟩
  obtain ⟨rfl,rfl⟩ := cut.unique i j hi hj he
  exact ⟨k+1,R k,by omega,hk,h1,he,cut,rfl⟩

/-- The later occurrence t is reached after exactly the size of its
x-side. This relation deliberately need not specify which stall to use. -/
def Match (g : Fin L → Snapshot n) (x y : Fin n) (d : Bool) (i t : Fin L) : Prop :=
  ∃ A, Cut (g t) x y A ∧ size A ≤ n-1 ∧ slot i d (size A) = t

variable {g : Fin L → Snapshot n}

theorem next_match (hl : n ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : ¬ Cycle g) (d : Bool) (i : Fin L)
    (hi : g i x y) : ∃ t, g t x y ∧ Match g x y d i t := by
  let H := fun k => g (slot i d k)
  have hne : x ≠ y := by
    intro h
    subst y
    exact (hs i).1 x hi
  have hstop : ¬ flood H x y (n-1) y := by
    intro hf
    have h' : flood H x y (L-1) y := flood_mono (by omega) hf
    obtain ⟨p,hp,_,_,_,hlen⟩ := flood_path hne h'
    exact ha ⟨i,x,y,d,p,hi,hp,hlen rfl⟩
  obtain ⟨a,A,_,hsize,heq,he,hcut,_⟩ :=
    flood_stall H x y (fun k => hc (slot i d k)) hstop
  exact ⟨slot i d a,he,A,hcut,by omega,by rw [heq]⟩

theorem match_injective (hl : n ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (d : Bool) (i j t : Fin L)
    (h : Match g x y d i t) (h' : Match g x y d j t) : i = j := by
  obtain ⟨A,ha,hsize,h1⟩ := h
  obtain ⟨B,hb,_,h2⟩ := h'
  have := ha.equal (hs t) (hc t) hb
  subst B
  exact slot_injective i j d (size A) (by omega) (h1.trans h2.symm)

theorem prev_match (hl : n ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : ¬ Cycle g) (d : Bool) (t : Fin L)
    (ht : g t x y) : ∃ i, g i x y ∧ Match g x y d i t :=
  onto (E := fun i => g i x y) (Match g x y d)
    (next_match hl hs hc ha d) (match_injective hl hs hc d) t ht

/-- Every occurrence is itself the unique edge across a cut. -/
theorem bridge (hl : n ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : ¬ Cycle g) (t : Fin L)
    (ht : g t x y) : ∃ A, Cut (g t) x y A := by
  obtain ⟨_,_,A,h,_,_⟩ := prev_match hl hs hc ha true t ht
  exact ⟨A,h⟩

/-- Compare the two orientations at the same bridge. The time displacements
are the sizes of complementary sides, so their sum is n. -/
theorem period (hl : n ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : ¬ Cycle g) (i : Fin L)
    (hi : g i x y) : g (slot i true n) x y := by
  obtain ⟨t,ht,A,hA,_,h1⟩ := next_match hl hs hc ha true i hi
  obtain ⟨j,hj,B,hB,_,h2⟩ := prev_match hl hs hc ha false t ((hs t).2 x y ht)
  have hcomp := hB.equal (hs t) (hc t) (hA.compl (hs t))
  have hsum : size A + size B = n := by rw [hcomp, size_compl]
  have hslot := slot_pair i j (size A) (size B) (by omega) (h1.trans h2.symm)
  rw [hsum] at hslot
  rw [← hslot]
  exact (hs j).2 y x hj

/-- Reducing the time coordinate by one in a window of n+1 slots. -/
theorem prev_one (g : Fin (n+1) → Snapshot n) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : ¬ Cycle g) (i : Fin (n+1))
    (hi : g i x y) (j : Fin (n+1))
    (hij : j.val+1 = i.val ∨ (i.val = 0 ∧ j.val = n)) : g j x y := by
  have h := period (Nat.le_succ n) hs hc ha i hi
  have hval := slot_cw i n (Nat.le_succ n)
  have hslot : slot i true n = j := Fin.ext (by omega)
  exact hslot ▸ h

theorem down (g : Fin (n+1) → Snapshot n) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : ¬ Cycle g) (i : Fin (n+1))
    (hi : g i x y) (j : Fin (n+1)) (hji : j.val ≤ i.val) : g j x y := by
  have aux (k : Nat) (i : Fin (n+1)) (hi : g i x y) (hk : j.val + k = i.val) :
      g j x y := by
    induction k generalizing i with
    | zero =>
        have : j = i := Fin.ext (by omega)
        exact this.symm ▸ hi
    | succ k ih =>
        let l : Fin (n+1) := ⟨j.val+k, by omega⟩
        exact ih l (prev_one g hs hc ha i hi l (Or.inl (by simp [l]; omega))) rfl
  exact aux (i.val-j.val) i hi (by omega)

/-- Rigidity on a single window of length n+1. -/
theorem window (g : Fin (n+1) → Snapshot n) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : ¬ Cycle g) (i j : Fin (n+1)) : g i = g j := by
  have move (t u : Fin (n+1)) (x y : Fin n) (ht : g t x y) : g u x y := by
    have hzero := down g hs hc ha t ht 0 (by simp)
    have hn := prev_one g hs hc ha 0 hzero ⟨n,by omega⟩ (Or.inr ⟨rfl,rfl⟩)
    exact down g hs hc ha _ hn u (by simp; omega)
  exact funext fun x => funext fun y => propext ⟨move i j x y,move j i x y⟩


/- Lift strict cycles in contiguous windows. There can be a gap of L-W
unused slots when a cyclic traversal of a W-slot window wraps around. -/
variable {W : Nat}

def place (b : Nat) (hb : b + W ≤ L) (i : Fin W) : Fin L :=
  ⟨b+i.val, by omega⟩

def expand (L : Nat) (i : Fin W) (d : Bool) (k : Nat) : Nat :=
  if d then
    if i.val + k < W then k else k + (L-W)
  else
    if k ≤ i.val then k else k + (L-W)

theorem expand_step (L : Nat) (i : Fin W) (d : Bool) (k : Nat) :
    expand L i d k < expand L i d (k+1) := by
  cases d <;> simp only [expand, Bool.false_eq_true, ite_false, ite_true] <;>
    split <;> split <;> omega

theorem expand_le (i : Fin W) (d : Bool) (k : Nat) (hk : k < W) (h : W ≤ L) :
    expand L i d k ≤ L-1 := by
  cases d <;> simp only [expand, Bool.false_eq_true, ite_false, ite_true] <;>
    split <;> omega

theorem expand_slot (b : Nat) (hb : b+W ≤ L) (i : Fin W)
    (d : Bool) (k : Nat) (hk : k < W) :
    place b hb (slot i d k) = slot (place b hb i) d (expand L i d k) := by
  have hex := expand_le i d k hk (L := L) (by omega)
  have hv : (place b hb i).val = b+i.val := rfl
  apply Fin.ext
  change b + (slot i d k).val = _
  cases d with
  | false =>
      have h := slot_ccw i k (by omega)
      have h' := slot_ccw (place b hb i) (expand L i false k) (by omega)
      have he : expand L i false k = if k ≤ i.val then k else k + (L-W) := rfl
      split at he <;> omega
  | true =>
      have h := slot_cw i k (by omega)
      have h' := slot_cw (place b hb i) (expand L i true k) (by omega)
      have he : expand L i true k = if i.val + k < W then k else k + (L-W) := rfl
      split at he <;> omega

theorem Path.delay {k l : Nat} {p : List (Fin n)} (hp : Path H x k y p)
    (h : k ≤ l) : Path H x l y p := by
  induction h with
  | refl => exact hp
  | step _ ih => exact ih.wait

theorem Path.retime {k : Nat} {p : List (Fin n)} (hp : Path H x k y p)
    (K : Nat → Snapshot n) (f : Nat → Nat) (hf : ∀ j, f j < f (j+1))
    (h : ∀ j, j < k → H (j+1) = K (f (j+1))) : Path K x (f k) y p := by
  induction hp with
  | start => exact Path.start.delay (Nat.zero_le _)
  | @wait j u q _ ih =>
      exact (ih (fun l hl => h l (by omega))).delay (Nat.le_of_lt (hf j))
  | @move j u v q _ he hnew ih =>
      have hpath := ih (fun l hl => h l (by omega))
      have hf' := hf j
      rw [h j (Nat.lt_succ_self j)] at he
      cases hval : f (j+1) with
      | zero => omega
      | succ r =>
          rw [hval] at he
          exact (hpath.delay (l := r) (by omega)).move he hnew

theorem restrict_acyclic (ha : ¬ Cycle g) (b : Nat) (hb : b+W ≤ L) :
    ¬ Cycle (fun i => g (place b hb i)) := by
  rintro ⟨i,u,v,d,p,he,hp,hlen⟩
  let K := fun k => g (slot (place b hb i) d k)
  have hact : ∀ j, j < W-1 →
      g (place b hb (slot i d (j+1))) = K (expand L i d (j+1)) := by
    intro j hj
    exact congrArg g (expand_slot b hb i d (j+1) (by omega))
  have h' := hp.retime K (expand L i d) (expand_step L i d) hact
  have hi := i.isLt
  have hle := expand_le i d (W-1) (by omega) (L := L) (by omega)
  exact ha ⟨place b hb i,u,v,d,p,he,h'.delay hle,hlen⟩

/-- All slots in a contiguous window of length n+1 have the same edges.
Every adjacent pair occurs in some such window for n positive. -/
theorem rigidity (hn : 0 < n) (hl : n+1 ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : ¬ Cycle g) (i j : Fin L) : g i = g j := by
  have adj (u v : Fin L) (huv : u.val+1 = v.val) : g u = g v := by
    let b := min u.val (L-(n+1))
    have hb : b + (n+1) ≤ L := by simp only [b]; omega
    let a : Fin (n+1) := ⟨u.val-b, by simp only [b]; omega⟩
    let c : Fin (n+1) := ⟨v.val-b, by simp only [b]; omega⟩
    have hu : place b hb a = u := Fin.ext (by simp only [place,a,b]; omega)
    have hv : place b hb c = v := Fin.ext (by simp only [place,c,b]; omega)
    have h := window (fun t => g (place b hb t))
      (fun t => hs _) (fun t => hc _) (restrict_acyclic ha b hb) a c
    rw [hu,hv] at h
    exact h
  let z : Fin L := ⟨0, by omega⟩
  have all (k : Nat) (hk : k < L) : g ⟨k,hk⟩ = g z := by
    induction k with
    | zero => rfl
    | succ k ih =>
        have hprev : k < L := by omega
        exact (adj ⟨k,hprev⟩ ⟨k+1,hk⟩ rfl).symm.trans (ih hprev)
  exact (all i.val i.isLt).trans (all j.val j.isLt).symm


/-!
## Short lifetimes

Index the input linearly by rounds 1 to L. A simple path from r to x
using at least three vertices cannot be closed by a later edge xr.
-/
def linear (g : Fin L → Snapshot n) (k : Nat) : Snapshot n :=
  fun x y => ∃ i : Fin L, i.val+1 = k ∧ g i x y

theorem linear_simple (hs : ∀ i, Simple (g i)) (k : Nat) : Simple (linear g k) := by
  constructor
  · rintro x ⟨i,_,he⟩
    exact (hs i).1 x he
  · rintro x y ⟨i,hi,he⟩
    exact ⟨i,hi,(hs i).2 x y he⟩

/-- Linear time k+1 is the distinguished closing edge. Its cyclic successor
order reaches the earlier linear slots after L-1-k initial waits. -/
theorem no_close (ha : ¬ Cycle g) (hs : ∀ i, Simple (g i)) {k : Nat}
    {p : List (Fin n)} (hp : Path (linear g) x k y p)
    (he : linear g (k+1) y x) (hsize : 3 ≤ p.length) : False := by
  obtain ⟨i,hi,hi'⟩ := he
  have hik : i.val = k := by omega
  let f := fun j : Nat => j+(L-1-k)
  let K := fun j => g (slot i true j)
  have hact (j : Nat) (hj : j < k) : linear g (j+1) = K (f (j+1)) := by
    have hpos : f (j+1) ≤ L := by simp only [f]; omega
    have hval : (slot i true (f (j+1))).val = j := by
      have h := slot_cw i (f (j+1)) hpos
      simp only [f] at *
      omega
    funext u v
    apply propext
    constructor
    · rintro ⟨l,hl,hl'⟩
      have heq : l = slot i true (f (j+1)) := Fin.ext (by omega)
      rw [heq] at hl'
      exact hl'
    · intro he'
      exact ⟨_,by rw [hval],he'⟩
  have hr := hp.retime K f (fun j => by simp only [f]; omega) hact
  have hle : f k ≤ L-1 := by simp only [f]; omega
  exact ha ⟨i,x,y,true,p,(hs i).2 y x hi',hr.delay hle,hsize⟩

theorem Path.head {k : Nat} {p : List (Fin n)} (hp : Path H x k y p) :
    p.head? = some y := by
  induction hp with
  | start => rfl
  | wait _ ih => exact ih
  | move => rfl

theorem Path.origin {k : Nat} {p : List (Fin n)} (hp : Path H x k y p) :
    x ∈ p := by
  induction hp with
  | start => simp
  | wait _ ih => exact ih
  | move _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Path.ends {k : Nat} {p : List (Fin n)} (hp : Path H x k y p)
    (hne : x ≠ y) : 2 ≤ p.length := by
  have ho := hp.origin
  have hd := hp.head
  cases p with
  | nil => simp at ho
  | cons u q =>
      cases q with
      | nil =>
          simp at ho hd
          exact False.elim (hne (ho.trans hd))
      | cons => simp

theorem Path.long {k : Nat} {p : List (Fin n)} (hp : Path H x k y p)
    (hne : x ≠ y) (hprev : p[1]? ≠ some x) : 3 ≤ p.length := by
  have ho := hp.origin
  have hd := hp.head
  have hl := hp.ends hne
  cases p with
  | nil => simp at ho
  | cons u q =>
      cases q with
      | nil => simp at hl
      | cons v q' =>
          cases q' with
          | nil =>
              simp at ho hd hprev
              rcases ho with h | h
              · exact False.elim (hne (h.trans hd))
              · exact False.elim (hprev h.symm)
          | cons => simp

/-- Path witnesses from every visited vertex to the current endpoint.
A nontrivial witness has predecessor p. -/
def Traces (H : Nat → Snapshot n) (j : Nat) (x : Fin n)
    (p : Option (Fin n)) (A : Fin n → Prop) : Prop :=
  ∀ r, A r → ∃ q, Path H r j x q ∧ (∀ v ∈ q, A v) ∧ (r ≠ x → q[1]? = p)

def Safe (H : Nat → Snapshot n) : Prop :=
  ∀ (k : Nat) (u v : Fin n) (q : List (Fin n)), Path H u k v q →
    H (k+1) v u → 3 ≤ q.length → False

theorem safe_linear (ha : ¬ Cycle g) (hs : ∀ i, Simple (g i)) :
    Safe (linear g) :=
  fun _ _ _ _ hp he hsize => no_close ha hs hp he hsize

theorem Traces.fresh (hs : ∀ k, Simple (H k)) (ha : Safe H) {k : Nat}
    {A : Fin n → Prop} {p : Option (Fin n)} (ht : Traces H k x p A)
    (he : H (k+1) x y) (hprev : p ≠ some y) : ¬ A y := by
  intro hy
  obtain ⟨q,hq,_,hp⟩ := ht y hy
  have hne : y ≠ x := fun h => (hs _).1 x (h ▸ he)
  exact ha k y x q hq he (hq.long hne (fun h => hprev ((hp hne).symm.trans h)))

/- A general witness ending at x and recording the set of all positions. -/
def join (A : Fin n → Prop) (x : Fin n) : Fin n → Prop := fun v => v = x ∨ A v

theorem join_same {A : Fin n → Prop} (hx : A x) : join A x = A := by
  funext v
  exact propext ⟨fun h => h.elim (fun h' => h'.symm ▸ hx) id, Or.inr⟩

theorem join_size {A : Fin n → Prop} (hx : ¬ A x) :
    size (join A x) = size A + 1 := by
  have hlo : size A < size (join A x) :=
    size_strict (fun _ h => Or.inr h) x hx (Or.inl rfl)
  have hsub : members (join A x) ⊆ x :: members A := by
    intro v hv
    rcases in_members.mp hv with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ (in_members.mpr h)
  have hhi := (members_nodup (join A x)).length_le_of_subset hsub
  change size (join A x) ≤ size A + 1 at hhi
  omega

theorem singleton_size (x : Fin n) : size (fun v => v = x) = 1 := by
  have h := join_size (x := x) (A := fun _ => False) (by simp)
  have hm : size (fun _ : Fin n => False) = 0 := by
    have he := size_compl (fun _ : Fin n => False)
    have h' : (fun _ : Fin n => ¬ False) = (fun _ => True) := by simp
    rw [h',size_all] at he
    omega
  rw [hm] at h
  have hsing : Temporal.join (fun _ => False) x = (fun v => v = x) := by
    funext v
    simp [Temporal.join]
  rw [hsing] at h
  exact h

theorem covers {A : Fin n → Prop} : size A = n ↔ ∀ v, A v := by
  constructor
  · intro h v
    by_cases hv : A v
    · exact hv
    have h' := size_strict (A := A) (B := fun _ => True)
      (fun _ _ => trivial) v hv trivial
    rw [size_all,h] at h'
    omega
  · intro h
    have he : A = (fun _ => True) := funext fun v => propext ⟨fun _ => trivial,fun _ => h v⟩
    rw [he,size_all]

inductive Walk (H : Nat → Snapshot n) (s : Fin n) :
    Nat → Fin n → (Fin n → Prop) → Prop where
  | start : Walk H s 0 s (fun v => v = s)
  | step {k x A y} : Walk H s k x A → (x = y ∨ H (k+1) x y) →
      Walk H s (k+1) y (join A y)

variable {s : Fin n}

theorem Walk.current {k : Nat} {A : Fin n → Prop} (hw : Walk H s k x A) : A x := by
  cases hw with
  | start => rfl
  | step => exact Or.inl rfl

theorem Walk.bound {k : Nat} {A : Fin n → Prop} (hw : Walk H s k x A) :
    size A ≤ k+1 := by
  induction hw with
  | start => rw [singleton_size]; omega
  | @step k u B v _ _ ih =>
      by_cases hv : B v
      · rw [join_same hv]; omega
      · rw [join_size hv]; omega


theorem Traces.start (H : Nat → Snapshot n) (x : Fin n) :
    Traces H 0 x none (fun v => v = x) := by
  intro r hr
  subst r
  exact ⟨[x], Path.start, by simp, by simp⟩

theorem Traces.wait {k : Nat} {A : Fin n → Prop} {p : Option (Fin n)}
    (ht : Traces H k x p A) : Traces H (k+1) x p A := by
  intro r hr
  obtain ⟨q,hq,hsub,hprev⟩ := ht r hr
  exact ⟨q,hq.wait,hsub,hprev⟩

theorem Traces.advance {k : Nat} {A : Fin n → Prop} {p : Option (Fin n)}
    (ht : Traces H k x p A) (he : H (k+1) x y) (hy : ¬ A y) :
    Traces H (k+1) y (some x) (join A y) := by
  intro r hr
  rcases hr with h | h
  · subst r
    refine ⟨[y],Path.start.delay (Nat.zero_le _),?_,by simp⟩
    intro v hv
    exact Or.inl (List.mem_singleton.mp hv)
  · obtain ⟨q,hq,hsub,_⟩ := ht r h
    have hnew : y ∉ q := fun hm => hy (hsub y hm)
    refine ⟨y :: q,hq.move he hnew,?_,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hsub v h')
    · intro _
      cases q with
      | nil => simp at hnew; have := hq.head; simp at this
      | cons u l =>
          have := hq.head
          simpa using this

/-- At the center of the marked excursion, the witnesses from the old
vertices can wait. The excursion vertex has a witness via the return edge.
After a further step, all nontrivial witnesses again share a predecessor. -/
theorem Traces.excursion {k : Nat} {A : Fin n → Prop} {p : Option (Fin n)}
    {r : Fin n} (ht : Traces H k x p A) (hx : A x)
    (hy : ¬ A y) (hr : ¬ A r) (hry : r ≠ y)
    (hret : H (k+2) y x) (he : H (k+3) x r) :
    Traces H (k+3) r (some x) (join (join A y) r) := by
  intro u hu
  rcases hu with hu | hu | hu
  · subst u
    refine ⟨[r],Path.start.delay (Nat.zero_le _),?_,by simp⟩
    intro v hv
    exact Or.inl (List.mem_singleton.mp hv)
  · subst u
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    have hrx : r ≠ x := fun h => hr (h.symm ▸ hx)
    have hq : Path H y (k+1) y [y] := Path.start.delay (Nat.zero_le _)
    have hq' := hq.move hret (by simp [hxy])
    refine ⟨[r,x,y],hq'.move he (by simp [hrx,hry]),?_,by simp⟩
    intro v hv
    simp at hv
    rcases hv with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (h.symm ▸ hx))
    · exact Or.inr (Or.inl h)
  · obtain ⟨q,hq,hsub,hp⟩ := ht.wait.wait.advance he hr u (Or.inr hu)
    refine ⟨q,hq,?_,hp⟩
    intro v hv
    rcases hsub v hv with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- The uncapped predecessor recurrence. The second index records whether
the one unit of excess has been spent. An excursion followed by another
move is batched with that move. A final excursion is treated separately. -/
inductive State (H : Nat → Snapshot n) (s : Fin n) :
    Nat → Nat → Fin n → Option (Fin n) → Prop where
  | start : State H s 0 0 s none
  | move {k b x p r} : State H s k b x p → H (k+1) x r → p ≠ some r →
      State H s (k+1) b r (some x)
  | wait {k x p} : State H s k 0 x p → State H s (k+1) 1 x p
  | jump {k x p y r} : State H s k 0 x p →
      H (k+1) x y → H (k+2) y x → H (k+3) x r →
      p ≠ some y → p ≠ some r → r ≠ y → State H s (k+3) 1 r (some x)

inductive Pending (H : Nat → Snapshot n) (s : Fin n) :
    Nat → Fin n → Option (Fin n) → Fin n → Prop where
  | finish {k x p y} : State H s k 0 x p → H (k+1) x y → H (k+2) y x →
      p ≠ some y → Pending H s (k+2) x p y

theorem Walk.wait {k : Nat} {A : Fin n → Prop} (hw : Walk H s k x A) :
    Walk H s (k+1) x A := by
  have h' := hw.step (y := x) (Or.inl rfl)
  rw [join_same hw.current] at h'
  exact h'

theorem Walk.outAndBack {k : Nat} {A : Fin n → Prop} (hw : Walk H s k x A)
    (he : H (k+1) x y) (hr : H (k+2) y x) :
    Walk H s (k+2) x (join A y) := by
  have h' := (hw.step (Or.inr he)).step (Or.inr hr)
  have hx : join A y x := Or.inr hw.current
  rw [join_same hx] at h'
  exact h'

/-- The state invariant counts exactly the distinct positions visited.
It holds without imposing a bound on the number of rounds here. -/
theorem State.sound (hs : ∀ k, Simple (H k)) (ha : Safe H) {k b : Nat}
    {p : Option (Fin n)} (h : State H s k b x p) :
    ∃ A, Walk H s k x A ∧ size A + b = k+1 ∧ Traces H k x p A := by
  induction h with
  | start =>
      exact ⟨_,Walk.start,by rw [singleton_size],Traces.start H s⟩
  | @move k b u p r _ he hprev ih =>
      obtain ⟨A,hw,hsize,ht⟩ := ih
      have hnew := ht.fresh hs ha he hprev
      exact ⟨_,hw.step (Or.inr he),by rw [join_size hnew]; omega,ht.advance he hnew⟩
  | @wait k u p _ ih =>
      obtain ⟨A,hw,hsize,ht⟩ := ih
      exact ⟨A,hw.wait,by omega,ht.wait⟩
  | @jump k u p v r _ h1 h2 h3 hpv hpr hrv ih =>
      obtain ⟨A,hw,hsize,ht⟩ := ih
      have hv := ht.fresh hs ha h1 hpv
      have hr := ht.wait.wait.fresh hs ha h3 hpr
      have hr' : ¬ join A v r := fun h' => h'.elim hrv hr
      have hwalk := (hw.outAndBack h1 h2).step (Or.inr h3)
      exact ⟨_,hwalk,by rw [join_size hr',join_size hv]; omega,
        ht.excursion hw.current hv hr hrv h2 h3⟩

theorem Pending.sound (hs : ∀ k, Simple (H k)) (ha : Safe H) {k : Nat}
    {p : Option (Fin n)} (h : Pending H s k x p y) :
    ∃ A, Walk H s k x A ∧ size A = k := by
  cases h with
  | finish h0 h1 h2 hp =>
      obtain ⟨A,hw,hsize,ht⟩ := h0.sound hs ha
      have hnew := ht.fresh hs ha h1 hp
      exact ⟨_,hw.outAndBack h1 h2,by rw [join_size hnew]; omega⟩


/-- The predecessor is absent or was actually visited. -/
def Valid (p : Option (Fin n)) (A : Fin n → Prop) : Prop :=
  ∀ v, p = some v → A v

theorem Valid.lift {p : Option (Fin n)} {A : Fin n → Prop}
    (h : Valid p A) (y : Fin n) : Valid p (join A y) :=
  fun v hv => Or.inr (h v hv)

/-- A walk with no repeated positions. The predecessor index allows the
last edge to be removed when the next move is an immediate reversal. -/
inductive Fresh (H : Nat → Snapshot n) (s : Fin n) :
    Nat → Fin n → (Fin n → Prop) → Option (Fin n) → Prop where
  | start : Fresh H s 0 s (fun v => v = s) none
  | move {k x A p y} : Fresh H s k x A p → H (k+1) x y → ¬ A y →
      Fresh H s (k+1) y (join A y) (some x)

theorem Fresh.current {k : Nat} {A : Fin n → Prop} {p : Option (Fin n)}
    (hf : Fresh H s k x A p) : A x := by
  cases hf with
  | start => rfl
  | move => exact Or.inl rfl

theorem Fresh.valid {k : Nat} {A : Fin n → Prop} {p : Option (Fin n)}
    (hf : Fresh H s k x A p) : Valid p A := by
  cases hf with
  | start => exact fun _ h => by contradiction
  | move h _ _ =>
      intro v hv
      have := Option.some.inj hv
      exact Or.inr (this ▸ h.current)

theorem Fresh.traces {k : Nat} {A : Fin n → Prop} {p : Option (Fin n)}
    (hf : Fresh H s k x A p) : Traces H k x p A := by
  induction hf with
  | start => exact Traces.start H s
  | move _ he hnew ih => exact ih.advance he hnew

theorem Fresh.state {k : Nat} {A : Fin n → Prop} {p : Option (Fin n)}
    (hf : Fresh H s k x A p) : State H s k 0 x p := by
  induction hf with
  | start => exact State.start
  | move hf he hnew ih => exact ih.move he (fun h => hnew (hf.valid _ h))

theorem Walk.full {k : Nat} {A : Fin n → Prop} (hw : Walk H s k x A)
    (hsize : size A = k+1) : ∃ p, Fresh H s k x A p := by
  induction hw with
  | start => exact ⟨_,Fresh.start⟩
  | @step k u B v hw he ih =>
      have hbound := hw.bound
      have hnew : ¬ B v := by
        intro h
        rw [join_same h] at hsize
        omega
      rw [join_size hnew] at hsize
      obtain ⟨p,hf⟩ := ih (by omega)
      have hne : u ≠ v := fun h => hnew (h ▸ hw.current)
      exact ⟨_,hf.move (he.resolve_left hne) hnew⟩

/-- A witness with just one repeated position is either an
ordinary spent state or a just-completed excursion with no following move. -/
def Spent (H : Nat → Snapshot n) (s : Fin n) (k : Nat) (x : Fin n)
    (A : Fin n → Prop) : Prop :=
  (∃ p, State H s k 1 x p ∧ Valid p A) ∨
    (∃ p y, Pending H s k x p y ∧ Valid p A ∧ A y)

theorem Fresh.repeat (hs : ∀ k, Simple (H k)) (ha : Safe H) {k : Nat}
    {A : Fin n → Prop} {p : Option (Fin n)} (hf : Fresh H s k x A p)
    (he : x = y ∨ H (k+1) x y) (hy : A y) : Spent H s (k+1) y A := by
  rcases he with he | he
  · subst y
    exact Or.inl ⟨_,hf.state.wait,hf.valid⟩
  have hp : p = some y := Classical.byContradiction
    (fun h => hf.traces.fresh hs ha he h hy)
  subst p
  cases hf with
  | @move j u B q v hprev hforward hnew =>
      have hpv : q ≠ some x := fun h => hnew (hprev.valid x h)
      exact Or.inr ⟨_,_,Pending.finish hprev.state hforward he hpv,
        hprev.valid.lift _, Or.inl rfl⟩

theorem Spent.advance {k : Nat} {A : Fin n → Prop} (h : Spent H s k x A)
    (hx : A x) (he : H (k+1) x y) (hy : ¬ A y) :
    Spent H s (k+1) y (join A y) := by
  have hvalid : Valid (some x) (join A y) :=
    fun v hv => Or.inr ((Option.some.inj hv) ▸ hx)
  left
  rcases h with ⟨p,hstate,hp⟩ | ⟨p,v,hpend,hp,hv⟩
  · exact ⟨_,hstate.move he (fun h => hy (hp _ h)),hvalid⟩
  · have hpy : p ≠ some y := fun h => hy (hp _ h)
    have hyv : y ≠ v := fun h => hy (h.symm ▸ hv)
    cases hpend with
    | finish h0 h1 h2 hpv => exact ⟨_,h0.jump h1 h2 he hpv hpy hyv,hvalid⟩

theorem Walk.once (hs : ∀ k, Simple (H k)) (ha : Safe H) {k : Nat}
    {A : Fin n → Prop} (hw : Walk H s k x A) (hsize : size A = k) :
    Spent H s k x A := by
  induction hw with
  | start => rw [singleton_size] at hsize; omega
  | @step k u B v hw he ih =>
      by_cases hv : B v
      · rw [join_same hv] at hsize ⊢
        obtain ⟨p,hf⟩ := hw.full hsize
        exact hf.repeat hs ha he hv
      · rw [join_size hv] at hsize
        have hne : u ≠ v := fun h => hv (h ▸ hw.current)
        exact (ih (by omega)).advance hw.current (he.resolve_left hne) hv

def Explores (g : Fin L → Snapshot n) (s : Fin n) : Prop :=
  ∃ x A, Walk (linear g) s L x A ∧ ∀ v, A v

def ShortAccept (g : Fin L → Snapshot n) (s : Fin n) : Prop :=
  (L+1 = n ∧ ∃ x p, State (linear g) s L 0 x p) ∨
  (L = n ∧ ((∃ x p, State (linear g) s L 1 x p) ∨
           (∃ x p y, Pending (linear g) s L x p y)))

/-- The exact decision equivalence for all lifetimes up to n, regardless
of connectivity. Connectivity is needed for the long-window theorem. -/
theorem short_correct (hs : ∀ i, Simple (g i)) (ha : ¬ Cycle g) (hl : L ≤ n) :
    Explores g s ↔ ShortAccept g s := by
  have hs' := linear_simple hs
  have ha' := safe_linear ha hs
  constructor
  · rintro ⟨x,A,hw,hall⟩
    have hsize := covers.mpr hall
    have hbound := hw.bound
    by_cases h : L+1 = n
    · obtain ⟨p,hf⟩ := hw.full (by omega)
      exact Or.inl ⟨h,x,p,hf.state⟩
    · right
      refine ⟨by omega,?_⟩
      rcases hw.once hs' ha' (by omega) with ⟨p,hp,_⟩ | ⟨p,y,hp,_,_⟩
      · exact Or.inl ⟨x,p,hp⟩
      · exact Or.inr ⟨x,p,y,hp⟩
  · rintro (⟨h,x,p,hp⟩ | ⟨h,⟨x,p,hp⟩ | ⟨x,p,y,hp⟩⟩)
    · obtain ⟨A,hw,hsize,_⟩ := hp.sound hs' ha'
      exact ⟨x,A,hw,covers.mp (by omega)⟩
    · obtain ⟨A,hw,hsize,_⟩ := hp.sound hs' ha'
      exact ⟨x,A,hw,covers.mp (by omega)⟩
    · obtain ⟨A,hw,hsize⟩ := hp.sound hs' ha'
      exact ⟨x,A,hw,covers.mp (by omega)⟩


/- Three arbitrary distinct representatives suffice. These are local,
implementation-independent statements about compression of predecessor
sets and common-neighbor sets. -/
section Compression
variable {α : Type}

def Three (Q : α → Prop) : Prop :=
  ∃ a b c, Q a ∧ Q b ∧ Q c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- Q is a subset of P and is exact unless it already contains three
distinct values. -/
def Represents (P Q : α → Prop) : Prop :=
  (∀ a, Q a → P a) ∧ ((∀ a, P a → Q a) ∨ Three Q)

variable {P Q R P' Q' : α → Prop}

theorem Three.lift (h : Three Q) (inc : ∀ a, Q a → R a) : Three R := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := h
  exact ⟨a,b,c,inc a ha,inc b hb,inc c hc,hab,hac,hbc⟩

theorem Represents.trans (h : Represents P Q) (h' : Represents Q R) :
    Represents P R := by
  refine ⟨fun a ha => h.1 a (h'.1 a ha),?_⟩
  rcases h'.2 with hr | hr
  · rcases h.2 with hq | hq
    · exact Or.inl (fun a ha => hr a (hq a ha))
    · exact Or.inr (hq.lift hr)
  · exact Or.inr hr

theorem Represents.union (h : Represents P Q) (h' : Represents P' Q') :
    Represents (fun a => P a ∨ P' a) (fun a => Q a ∨ Q' a) := by
  refine ⟨fun a ha => ha.imp (h.1 a) (h'.1 a),?_⟩
  rcases h.2 with hq | hq
  · rcases h'.2 with hq' | hq'
    · exact Or.inl (fun a ha => ha.imp (hq a) (hq' a))
    · exact Or.inr (hq'.lift (fun _ ha => Or.inr ha))
  · exact Or.inr (hq.lift (fun _ ha => Or.inl ha))

theorem Represents.exists_iff (h : Represents P Q) :
    (∃ a, P a) ↔ ∃ a, Q a := by
  constructor
  · rintro ⟨a,ha⟩
    rcases h.2 with hq | ⟨b,_,_,hb,_⟩
    · exact ⟨a,hq a ha⟩
    · exact ⟨b,hb⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,h.1 a ha⟩

theorem Represents.avoid (h : Represents P Q) (u v : α) :
    (∃ p, P p ∧ p ≠ u ∧ p ≠ v) ↔ ∃ p, Q p ∧ p ≠ u ∧ p ≠ v := by
  constructor
  · rintro ⟨p,hp,hpu,hpv⟩
    rcases h.2 with hq | ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
    · exact ⟨p,hq p hp,hpu,hpv⟩
    · by_cases hu : a = u ∨ a = v
      · by_cases hv : b = u ∨ b = v
        · exact ⟨c,hc,by grind⟩
        · exact ⟨b,hb,by grind⟩
      · exact ⟨a,ha,by grind⟩
  · rintro ⟨p,hp,hpu,hpv⟩
    exact ⟨p,h.1 p hp,hpu,hpv⟩

theorem Represents.avoid_one (h : Represents P Q) (u : α) :
    (∃ p, P p ∧ p ≠ u) ↔ ∃ p, Q p ∧ p ≠ u := by
  simpa using h.avoid u u

variable {U V : Option α → Prop}

theorem jump_compression (h : Represents U V) (c : Represents P Q) (r : α) :
    (∃ p y, U p ∧ P y ∧ p ≠ some y ∧ p ≠ some r ∧ r ≠ y) ↔
      ∃ p y, V p ∧ Q y ∧ p ≠ some y ∧ p ≠ some r ∧ r ≠ y := by
  constructor
  · rintro ⟨p,y,hp,hy,hpy,hpr,hry⟩
    obtain ⟨p',hp',hpy',hpr'⟩ :=
      (h.avoid (some y) (some r)).mp ⟨p,hp,hpy,hpr⟩
    cases p' with
    | none =>
        obtain ⟨z,hz,hzr⟩ := (c.avoid_one r).mp ⟨y,hy,Ne.symm hry⟩
        exact ⟨none,z,hp',hz,by simp,hpr',Ne.symm hzr⟩
    | some u =>
        obtain ⟨z,hz,hzu,hzr⟩ := (c.avoid u r).mp
          ⟨y,hy,fun h => hpy' (congrArg some h.symm),Ne.symm hry⟩
        exact ⟨some u,z,hp',hz,fun h => hzu (Option.some.inj h.symm),hpr',Ne.symm hzr⟩
  · rintro ⟨p,y,hp,hy,hpy,hpr,hry⟩
    exact ⟨p,y,h.1 _ hp,c.1 _ hy,hpy,hpr,hry⟩

theorem finish_compression (h : Represents U V) (c : Represents P Q) :
    (∃ p y, U p ∧ P y ∧ p ≠ some y) ↔
      ∃ p y, V p ∧ Q y ∧ p ≠ some y := by
  constructor
  · rintro ⟨p,y,hp,hy,hpy⟩
    obtain ⟨p',hp',hpy'⟩ := (h.avoid_one (some y)).mp ⟨p,hp,hpy⟩
    cases p' with
    | none =>
        obtain ⟨z,hz⟩ := c.exists_iff.mp ⟨y,hy⟩
        exact ⟨none,z,hp',hz,by simp⟩
    | some u =>
        obtain ⟨z,hz,hzu⟩ := (c.avoid_one u).mp
          ⟨y,hy,fun h => hpy' (congrArg some h.symm)⟩
        exact ⟨some u,z,hp',hz,fun h => hzu (Option.some.inj h.symm)⟩
  · rintro ⟨p,y,hp,hy,hpy⟩
    exact ⟨p,y,h.1 _ hp,c.1 _ hy,hpy⟩

end Compression

/-!
## The static metric branch

All edges are bridges. To lower-bound an exploring walk, compare its
length with an arbitrary walk to its endpoint. The first visit of a
vertex across a bridge forces the comparison walk to pass the old
endpoint earlier. For the upper bound, insert out-and-back traversals
until every vertex has been visited.
-/

theorem Walk.transport {k : Nat} {A : Fin n → Prop} (hw : Walk H s k x A)
    (K : Nat → Snapshot n)
    (h : ∀ j, j < k → ∀ u v, H (j+1) u v → K (j+1) u v) : Walk K s k x A := by
  induction hw with
  | start => exact Walk.start
  | @step j u B v _ he ih =>
      have h' := ih (fun l hl => h l (by omega))
      exact h'.step (he.imp_right (h j (by omega) u v))

theorem Walk.delay {k l : Nat} {A : Fin n → Prop} (hw : Walk H s k x A)
    (h : k ≤ l) : Walk H s l x A := by
  induction h with
  | refl => exact hw
  | step _ ih => exact ih.wait

theorem Walk.earlier {k : Nat} {A : Fin n → Prop} (hw : Walk H s k x A)
    (hy : A y) : ∃ j, j ≤ k ∧ ∃ B, Walk H s j y B := by
  induction hw with
  | start =>
      change y = s at hy
      subst y
      exact ⟨0,by omega,_,Walk.start⟩
  | @step k u B v hw he ih =>
      rcases hy with h | h
      · subst v
        exact ⟨k+1,by omega,_,hw.step he⟩
      · obtain ⟨j,hj,h'⟩ := ih h
        exact ⟨j,by omega,h'⟩

abbrev fixed (G : Snapshot n) : Nat → Snapshot n := fun _ => G
variable {G : Snapshot n}

/-- A shortest static walk to the specified target. Waits are allowed in
arbitrary comparison walks and cannot shorten a distance. -/
def Distance (G : Snapshot n) (s x : Fin n) (d : Nat) : Prop :=
  (∃ A, Walk (fixed G) s d x A) ∧ ∀ j B, Walk (fixed G) s j x B → d ≤ j

theorem Walk.hasDistance {k : Nat} {A : Fin n → Prop}
    (hw : Walk (fixed G) s k x A) : ∃ d, Distance G s x d := by
  have aux (m : Nat) (h : ∃ d, d ≤ m ∧ ∃ B, Walk (fixed G) s d x B) :
      ∃ d, Distance G s x d := by
    induction m with
    | zero =>
        obtain ⟨d,hd,hB⟩ := h
        exact ⟨d,hB,fun _ _ _ => by omega⟩
    | succ m ih =>
        by_cases h' : ∃ d, d ≤ m ∧ ∃ B, Walk (fixed G) s d x B
        · exact ih h'
        obtain ⟨d,hd,hB⟩ := h
        refine ⟨d,hB,?_⟩
        intro j B hj
        by_cases hjm : j ≤ m
        · exact False.elim (h' ⟨j,hjm,B,hj⟩)
        · omega
  exact aux k ⟨k,by omega,A,hw⟩

theorem Walk.shortest {k : Nat} {A : Fin n → Prop}
    (hw : Walk (fixed G) s k x A)
    (hmin : ∀ j B, Walk (fixed G) s j x B → k ≤ j) :
    size A = k+1 := by
  induction hw with
  | start => exact singleton_size _
  | @step k u B v hw he ih =>
      have hnew : ¬ B v := by
        intro hv
        obtain ⟨j,hj,C,hc⟩ := hw.earlier hv
        have := hmin j C hc
        omega
      have hprefix : ∀ j C, Walk (fixed G) s j u C → k ≤ j := by
        intro j C hc
        have := hmin (j+1) _ (hc.step he)
        omega
      rw [join_size hnew,ih hprefix]

theorem Cut.preserves (hs : Simple G) {C : Fin n → Prop} (h : Cut G x y C)
    {k : Nat} {u : Fin n} {A : Fin n → Prop} (hw : Walk (fixed G) s k u A)
    (hy : ¬ A y) : C s ↔ C u := by
  induction hw with
  | start => exact Iff.rfl
  | @step k a B b hw he ih =>
      have hprev : ¬ B y := fun h' => hy (Or.inr h')
      rw [ih hprev]
      rcases he with he | he
      · rw [he]
      constructor
      · intro ha
        by_cases hb : C b
        · exact hb
        have hby := (h.unique a b ha hb he).2
        exact False.elim (hy (Or.inl hby.symm))
      · intro hb
        by_cases ha : C a
        · exact ha
        have hay := (h.unique b a hb ha (hs.2 a b he)).2
        exact False.elim (hprev (hay ▸ hw.current))

theorem Cut.crossing {C : Fin n → Prop} (h : Cut G x y C) (hstart : C s)
    {k : Nat} {u : Fin n} {A : Fin n → Prop}
    (hw : Walk (fixed G) s k u A) (hout : ¬ C u) :
    ∃ j, j < k ∧ ∃ B, Walk (fixed G) s j x B := by
  induction hw with
  | start => exact False.elim (hout hstart)
  | @step k a B b hw he ih =>
      by_cases ha : C a
      · have hab : a ≠ b := fun heq => hout (heq ▸ ha)
        have hax := (h.unique a b ha hout (he.resolve_left hab)).1
        exact ⟨k, by omega, B, hax ▸ hw⟩
      · obtain ⟨j,hj,h'⟩ := ih ha
        exact ⟨j,by omega,h'⟩

/-- Twice the number of visited vertices, less two, is bounded by the
length of the given walk plus the length of any walk to the same target. -/
theorem Walk.lower (hs : Simple G)
    (hb : ∀ u v, G u v → ∃ C, Cut G u v C)
    {k d : Nat} {A B : Fin n → Prop} (hw : Walk (fixed G) s k x A)
    (hshort : Walk (fixed G) s d x B) : 2 * size A ≤ k + d + 2 := by
  induction hw generalizing d B with
  | start => rw [singleton_size]; omega
  | @step k u D v hw he ih =>
      by_cases hv : D v
      · rw [join_same hv]
        have hr : v = u ∨ G v u := he.imp Eq.symm (hs.2 _ _)
        have := ih (hshort.step hr)
        omega
      · rw [join_size hv]
        have huv : u ≠ v := fun h => hv (h ▸ hw.current)
        obtain ⟨C,hC⟩ := hb u v (he.resolve_left huv)
        have hstart := (hC.preserves hs hw hv).mpr hC.inside
        obtain ⟨j,hj,E,hE⟩ := hC.crossing hstart hshort hC.outside
        have := ih hE
        omega

theorem join_commute (A : Fin n → Prop) (x y : Fin n) :
    join (join A x) y = join (join A y) x := by
  funext v
  apply propext
  change (v=y ∨ v=x ∨ A v) ↔ (v=x ∨ v=y ∨ A v)
  exact or_left_comm

theorem Walk.insertPair (hs : Simple G) {k : Nat} {u v : Fin n}
    {A : Fin n → Prop} (hw : Walk (fixed G) s k x A) (hu : A u) (he : G u v) :
    Walk (fixed G) s (k+2) x (join A v) := by
  induction hw with
  | start =>
      change u = s at hu
      subst u
      exact Walk.start.outAndBack he (hs.2 _ _ he)
  | @step k a B b hw hnext ih =>
      rcases hu with hu | hu
      · subst u
        exact (hw.step hnext).outAndBack he (hs.2 _ _ he)
      · rw [join_commute B b v]
        exact (ih hu).step hnext

theorem Walk.fill (hs : Simple G) (hc : Connected G) {k : Nat}
    {A : Fin n → Prop} (hw : Walk (fixed G) s k x A) (m : Nat)
    (hm : size A + m = n) :
    ∃ B, Walk (fixed G) s (k + 2*m) x B ∧ ∀ v, B v := by
  induction m generalizing A k with
  | zero =>
      have hsize : size A = n := by omega
      exact ⟨A,hw,covers.mp hsize⟩
  | succ m ih =>
      have hout : ∃ v, ¬ A v := by
        by_cases h : ∀ v, A v
        · have := covers.mpr h
          omega
        · exact Classical.byContradiction
            (fun hn => h (fun v => Classical.byContradiction (fun h' => hn ⟨v,h'⟩)))
      obtain ⟨u,v,hu,hv,he⟩ := hc A ⟨x,hw.current⟩ hout
      have hnew := hw.insertPair hs hu he
      have hsize : size (join A v) + m = n := by rw [join_size hv]; omega
      have hlen : k + 2*(m+1) = k+2 + 2*m := by omega
      rw [hlen]
      exact ih hnew hsize

/-- The distance criterion is equivalent to exploration when the given
sequence has length at least n+1 and satisfies both promises. -/
def LongAccept (g : Fin L → Snapshot n) (s : Fin n) : Prop :=
  ∃ (i : Fin L) (x : Fin n) (d : Nat), Distance (g i) s x d ∧ 2*n ≤ L + d + 2

theorem long_correct (hs : ∀ t, Simple (g t)) (hc : ∀ t, Connected (g t))
    (ha : ¬ Cycle g) (hl : n+1 ≤ L) : Explores g s ↔ LongAccept g s := by
  have hn : 0 < n := Nat.zero_lt_of_lt s.isLt
  have eq := rigidity hn hl hs hc ha
  constructor
  · rintro ⟨x,A,hw,hall⟩
    let i : Fin L := ⟨0,by omega⟩
    have hfixed : Walk (fixed (g i)) s L x A := by
      apply hw.transport
      rintro j _ u v ⟨l,_,he⟩
      rw [eq l i] at he
      exact he
    obtain ⟨d,hd⟩ := hfixed.hasDistance
    obtain ⟨B,hB⟩ := hd.1
    have hb : ∀ u v, g i u v → ∃ C, Cut (g i) u v C :=
      fun _ _ he => bridge (by omega) hs hc ha i he
    have hlow := hfixed.lower (hs i) hb hB
    rw [covers.mpr hall] at hlow
    exact ⟨i,x,d,hd,hlow⟩
  · rintro ⟨i,x,d,hd,hbound⟩
    obtain ⟨A,hA⟩ := hd.1
    have hsize := hA.shortest hd.2
    have hle : size A ≤ n := by
      have h' := size_mono (A := A) (B := fun _ => True) (fun _ _ => trivial)
      rw [size_all] at h'
      exact h'
    obtain ⟨B,hB,hall⟩ := hA.fill (hs i) (hc i) (n-size A) (by omega)
    have hpad := hB.delay (l := L) (by omega)
    refine ⟨x,B,?_,hall⟩
    apply hpad.transport
    intro j hj u v he
    refine ⟨⟨j,hj⟩,rfl,?_⟩
    rw [eq ⟨j,hj⟩ i]
    exact he

def Accept (g : Fin L → Snapshot n) (s : Fin n) : Prop :=
  (L ≤ n ∧ ShortAccept g s) ∨ (n+1 ≤ L ∧ LongAccept g s)

/-- End-to-end mathematical decision rule. The recurrence and metric test
are specified relationally. No computational cost model is assumed here. -/
theorem correct (hs : ∀ t, Simple (g t)) (hc : ∀ t, Connected (g t))
    (ha : ¬ Cycle g) (s : Fin n) : Explores g s ↔ Accept g s := by
  by_cases hl : L ≤ n
  · have hn : ¬ n+1 ≤ L := by omega
    simpa [Accept,hl,hn] using (short_correct hs ha hl (s := s))
  · have hn : n+1 ≤ L := by omega
    simpa [Accept,hl,hn] using (long_correct hs hc ha hn (s := s))


/-!
## Simultaneous compression of the whole recurrence

The local representation conditions allow arbitrary choices when three
or more distinct entries are available. No assumption is made about
which representatives are kept or in what order they arrive.
-/

abbrev Table (n : Nat) := Nat → Nat → Fin n → Option (Fin n) → Prop
abbrev CommonTable (n : Nat) := Nat → Fin n → Fin n → Prop

def common (H : Nat → Snapshot n) : CommonTable n :=
  fun k x y => H (k+1) x y ∧ H (k+2) y x

/-- Entries generated by the incoming transitions from the stored tables
T and D, before capping the resulting predecessor set. -/
inductive Generate (H : Nat → Snapshot n) (s : Fin n)
    (T : Table n) (D : CommonTable n) :
    Nat → Nat → Fin n → Option (Fin n) → Prop where
  | start : Generate H s T D 0 0 s none
  | move {k b x p r} : T k b x p → H (k+1) x r → p ≠ some r →
      Generate H s T D (k+1) b r (some x)
  | wait {k x p} : T k 0 x p → Generate H s T D (k+1) 1 x p
  | jump {k x p y r} : T k 0 x p → D k x y → H (k+3) x r →
      p ≠ some y → p ≠ some r → r ≠ y → Generate H s T D (k+3) 1 r (some x)

variable {T : Table n} {D : CommonTable n}

theorem generate_represents {k b : Nat}
    (hc : ∀ j v, Represents (common H j v) (D j v))
    (ih : ∀ j, j < k → ∀ a v, Represents (State H s j a v) (T j a v)) :
    Represents (State H s k b x) (Generate H s T D k b x) := by
  constructor
  · intro p hp
    cases hp with
    | start => exact State.start
    | @move j a u q r hq he hqr =>
        exact ((ih j (by omega) b u).1 q hq).move he hqr
    | @wait j u q hq =>
        exact ((ih j (by omega) 0 x).1 p hq).wait
    | @jump j u q y r hq hy he hqy hqr hry =>
        obtain ⟨h1,h2⟩ := (hc j u).1 y hy
        exact ((ih j (by omega) 0 u).1 q hq).jump h1 h2 he hqy hqr hry
  · by_cases h : Three (Generate H s T D k b x)
    · exact Or.inr h
    left
    intro p hp
    cases hp with
    | start => exact Generate.start
    | @move j a u q r hq he hqr =>
        obtain ⟨q',hq',hqr'⟩ :=
          ((ih j (by omega) b u).avoid_one (some x)).mp ⟨q,hq,hqr⟩
        exact Generate.move hq' he hqr'
    | @wait j u q hq =>
        rcases (ih j (by omega) 0 x).2 with hfull | hthree
        · exact Generate.wait (hfull _ hq)
        · exact False.elim (h (hthree.lift (fun _ hp => Generate.wait hp)))
    | @jump j u q y r hq h1 h2 he hqy hqr hry =>
        obtain ⟨q',y',hq',hy',hqy',hqr',hry'⟩ :=
          (jump_compression (ih j (by omega) 0 u) (hc j u) x).mp
            ⟨q,y,hq,⟨h1,h2⟩,hqy,hqr,hry⟩
        exact Generate.jump hq' hy' he hqy' hqr' hry'

theorem table_represents
    (hc : ∀ j v, Represents (common H j v) (D j v))
    (ht : ∀ j a v, Represents (Generate H s T D j a v) (T j a v))
    (k b : Nat) (x : Fin n) : Represents (State H s k b x) (T k b x) := by
  induction k using Nat.strongRecOn generalizing b x with
  | ind k ih => exact (generate_represents hc ih).trans (ht k b x)

def CappedShort (n L : Nat) (T : Table n) (D : CommonTable n) : Prop :=
  (L+1 = n ∧ ∃ x p, T L 0 x p) ∨
    (L = n ∧ ((∃ x p, T L 1 x p) ∨
      (∃ j x, j+2 = L ∧ ∃ p y, T j 0 x p ∧ D j x y ∧ p ≠ some y)))

theorem cap_iff
    (hc : ∀ j v, Represents (common (linear g) j v) (D j v))
    (ht : ∀ j a v, Represents (Generate (linear g) s T D j a v) (T j a v)) :
    ShortAccept g s ↔ CappedShort n L T D := by
  have rep := table_represents hc ht
  have final (b : Nat) : (∃ x p, State (linear g) s L b x p) ↔ ∃ x p, T L b x p :=
    exists_congr fun x => (rep L b x).exists_iff
  unfold ShortAccept CappedShort
  rw [final 0,final 1]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨x,p,y,h⟩
    cases h with
    | @finish j u q v h0 h1 h2 hp =>
        exact ⟨j,x,rfl,(finish_compression (rep j 0 x) (hc j x)).mp
          ⟨p,y,h0,⟨h1,h2⟩,hp⟩⟩
  · rintro ⟨j,x,hj,h⟩
    obtain ⟨p,y,h0,⟨h1,h2⟩,hp⟩ :=
      (finish_compression (rep j 0 x) (hc j x)).mpr h
    subst L
    exact ⟨x,p,y,Pending.finish h0 h1 h2 hp⟩

/-- The short test can use any capped tables obeying the stated local
invariants. The guard forces the correct branch without needing to
evaluate the recurrence when the horizon is long. -/
theorem capped_correct (hs : ∀ t, Simple (g t)) (hc : ∀ t, Connected (g t))
    (ha : ¬ Cycle g) (s : Fin n)
    (hd : ∀ j v, Represents (common (linear g) j v) (D j v))
    (ht : ∀ j a v, Represents (Generate (linear g) s T D j a v) (T j a v)) :
    Explores g s ↔ (L ≤ n ∧ CappedShort n L T D) ∨ (n+1 ≤ L ∧ LongAccept g s) := by
  rw [correct hs hc ha,Accept,cap_iff hd ht]


/-- No four distinct entries. -/
def Small {α : Type} (P : α → Prop) : Prop :=
  ∀ a b c d, P a → P b → P c → P d →
    a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d

theorem choose_cap {α : Type} (P : α → Prop) :
    ∃ Q, Represents P Q ∧ Small Q := by
  by_cases h : Three P
  · obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := h
    let Q := fun x => x = a ∨ x = b ∨ x = c
    refine ⟨Q,⟨?_,Or.inr ?_⟩,?_⟩
    · intro x hx
      rcases hx with h | h | h
      · exact h.symm ▸ ha
      · exact h.symm ▸ hb
      · exact h.symm ▸ hc
    · exact ⟨a,b,c,Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl),hab,hac,hbc⟩
    · intro u v w z hu hv hw hz
      simp only [Q] at hu hv hw hz
      grind
  · refine ⟨P,⟨fun _ hp => hp,Or.inl (fun _ hp => hp)⟩,?_⟩
    intro a b c d ha hb hc _
    exact Classical.byContradiction fun h' =>
      h ⟨a,b,c,ha,hb,hc,fun e => h' (Or.inl e),
        fun e => h' (Or.inr (Or.inl e)),
        fun e => h' (Or.inr (Or.inr (Or.inr (Or.inl e))))⟩

noncomputable def cap {α : Type} (P : α → Prop) : α → Prop :=
  Classical.choose (choose_cap P)

theorem cap_spec {α : Type} (P : α → Prop) : Represents P (cap P) ∧ Small (cap P) :=
  Classical.choose_spec (choose_cap P)

noncomputable def commonBuffer (H : Nat → Snapshot n) : CommonTable n :=
  fun k v => cap (common H k v)

/-- Well-founded simultaneous recurrence in the round index. Earlier
tables alone are consulted by Generate. Classical choice permits any
three representatives and does not specify their order in memory. -/
noncomputable def buffer (H : Nat → Snapshot n) (s : Fin n) (k : Nat) :
    Nat → Fin n → Option (Fin n) → Prop :=
  fun b x =>
    cap (Generate H s
      (fun j => if _h : j < k then buffer H s j else fun _ _ _ => False)
      (commonBuffer H) k b x)
termination_by k

theorem prior_only (H : Nat → Snapshot n) (s : Fin n) (T : Table n)
    (D : CommonTable n) (k b : Nat) (x : Fin n) :
    Generate H s (fun j => if _h : j < k then T j else fun _ _ _ => False) D k b x =
      Generate H s T D k b x := by
  funext p
  apply propext
  constructor
  · intro h
    cases h with
    | start => exact Generate.start
    | move hp he hpr =>
        rw [dite_eq_left (by omega)] at hp
        exact Generate.move hp he hpr
    | wait hp =>
        rw [dite_eq_left (by omega)] at hp
        exact Generate.wait hp
    | jump hp hy he hpy hpr hry =>
        rw [dite_eq_left (by omega)] at hp
        exact Generate.jump hp hy he hpy hpr hry
  · intro h
    cases h with
    | start => exact Generate.start
    | move hp he hpr =>
        exact Generate.move (by rw [dite_eq_left (by omega)]; exact hp) he hpr
    | wait hp =>
        exact Generate.wait (by rw [dite_eq_left (by omega)]; exact hp)
    | jump hp hy he hpy hpr hry =>
        exact Generate.jump (by rw [dite_eq_left (by omega)]; exact hp) hy he hpy hpr hry

theorem buffer_spec (H : Nat → Snapshot n) (s : Fin n) (k b : Nat) (x : Fin n) :
    Represents (Generate H s (buffer H s) (commonBuffer H) k b x)
      (buffer H s k b x) ∧ Small (buffer H s k b x) := by
  conv =>
    lhs
    rhs
    rw [buffer]
    simp only [prior_only]
  conv =>
    rhs
    arg 1
    rw [buffer]
    simp only [prior_only]
  exact cap_spec _

theorem decision (hs : ∀ t, Simple (g t)) (hc : ∀ t, Connected (g t))
    (ha : ¬ Cycle g) (s : Fin n) :
    Explores g s ↔
      (L ≤ n ∧ CappedShort n L (buffer (linear g) s) (commonBuffer (linear g))) ∨
      (n+1 ≤ L ∧ LongAccept g s) :=
  capped_correct hs hc ha s (fun j x => (cap_spec (common (linear g) j x)).1)
    (fun j b x => (buffer_spec (linear g) s j b x).1)


/-!
## Agreement with increasing linear time

Here the statement uses the ordinary chronological definition: a simple
path, then a later closing edge. To check cyclic rotation and reversal,
put an antisymmetric integer cost on a distinguished edge. In a graph
with no chronological strict cycle, every closed walk has cost zero because
removing an immediate reversal preserves the cost. A cyclic
witness would give a chronological closed walk of cost one or minus one.
-/
def Chronological (g : Fin L → Snapshot n) : Prop :=
  ∃ (k : Nat) (u v : Fin n) (p : List (Fin n)),
    Path (linear g) u k v p ∧ linear g (k+1) v u ∧ 3 ≤ p.length

theorem chrono_safe (ha : ¬ Chronological g) : Safe (linear g) :=
  fun k u v q hp he hsize => ha ⟨k,u,v,q,hp,he,hsize⟩

abbrev Cost (n : Nat) := Fin n → Fin n → Int

def skew (c : Cost n) : Prop := ∀ u v, c u v = - c v u

def charge (a b : Fin n) : Cost n :=
  fun u v => (if u = a ∧ v = b then 1 else 0) - (if v = a ∧ u = b then 1 else 0)

theorem skew_charge (a b : Fin n) : skew (charge a b) := by
  intro u v
  unfold charge
  omega

/-- A walk with an accumulated cost. -/
inductive Route (H : Nat → Snapshot n) (c : Cost n) (s : Fin n) :
    Nat → Fin n → Int → Prop where
  | start : Route H c s 0 s 0
  | wait {k x w} : Route H c s k x w → Route H c s (k+1) x w
  | move {k x y w} : Route H c s k x w → H (k+1) x y →
      Route H c s (k+1) y (w + c x y)

/-- A reduced route carries a simple path and its previous vertex. -/
inductive Reduced (H : Nat → Snapshot n) (c : Cost n) (s : Fin n) :
    Nat → Fin n → (Fin n → Prop) → Option (Fin n) → Int → Prop where
  | start : Reduced H c s 0 s (fun v => v = s) none 0
  | wait {k x A p w} : Reduced H c s k x A p w → Reduced H c s (k+1) x A p w
  | move {k x A p y w} : Reduced H c s k x A p w → H (k+1) x y → ¬ A y →
      Reduced H c s (k+1) y (join A y) (some x) (w + c x y)

variable {c : Cost n} {w : Int}

theorem Reduced.traces {k : Nat} {A : Fin n → Prop} {p : Option (Fin n)}
    (hr : Reduced H c s k x A p w) : Traces H k x p A := by
  induction hr with
  | start => exact Traces.start _ _
  | wait _ ih => exact ih.wait
  | move _ he hnew ih => exact ih.advance he hnew

theorem Reduced.origin {k : Nat} {A : Fin n → Prop} {p : Option (Fin n)}
    (hr : Reduced H c s k x A p w) : A s ∧ (x = s → w = 0) := by
  induction hr with
  | start => exact ⟨rfl,fun _ => rfl⟩
  | wait _ ih => exact ih
  | move _ _ hnew ih =>
      exact ⟨Or.inr ih.1,fun h => False.elim (hnew (h.symm ▸ ih.1))⟩

theorem Reduced.pop (hsk : skew c) {k : Nat} {A : Fin n → Prop}
    {p : Option (Fin n)} (hr : Reduced H c s k x A p w) (hp : p = some y) :
    ∃ B q, Reduced H c s (k+1) y B q (w + c x y) := by
  induction hr with
  | start => contradiction
  | wait _ ih =>
      obtain ⟨B,q,h⟩ := ih hp
      exact ⟨B,q,h.wait⟩
  | @move j u B q v a hr _ _ _ =>
      have huy := Option.some.inj hp
      subst y
      have hsum : a + c u v + c v u = a := by
        have := hsk u v
        omega
      rw [hsum]
      exact ⟨B,q,hr.wait.wait⟩

theorem Route.reduce (hs : ∀ k, Simple (H k)) (ha : Safe H) (hsk : skew c)
    {k : Nat} (hr : Route H c s k x w) :
    ∃ A p, Reduced H c s k x A p w := by
  induction hr with
  | start => exact ⟨_,_,Reduced.start⟩
  | wait _ ih =>
      obtain ⟨A,p,h⟩ := ih
      exact ⟨A,p,h.wait⟩
  | @move j u v a _ he ih =>
      obtain ⟨A,p,h⟩ := ih
      by_cases hp : p = some v
      · exact h.pop hsk hp
      · exact ⟨_,_,h.move he (h.traces.fresh hs ha he hp)⟩

theorem Route.zero (hs : ∀ k, Simple (H k)) (ha : Safe H) (hsk : skew c)
    {k : Nat} (hr : Route H c s k s w) : w = 0 := by
  obtain ⟨_,_,h⟩ := hr.reduce hs ha hsk
  exact h.origin.2 rfl

theorem Path.self {k : Nat} {p : List (Fin n)} (hp : Path H x k y p)
    (heq : y = x) : p = [x] := by
  induction hp with
  | start => rfl
  | wait _ ih => exact ih heq
  | move hp _ hnew _ => exact False.elim (hnew (heq.symm ▸ hp.origin))

/-- The non-closing part of a simple cycle avoids its closing edge. -/
theorem Path.uncharged {k : Nat} {p : List (Fin n)} {v : Fin n}
    (hp : Path H x k v p) (h : y ∉ p ∨ (v = y ∧ 3 ≤ p.length)) :
    Route H (charge x y) x k v 0 := by
  induction hp with
  | start => exact Route.start
  | wait _ ih => exact (ih h).wait
  | @move j u v q hp he hnew ih =>
      have hy : y ∉ q := by
        rcases h with h | ⟨hv,_⟩
        · exact fun h' => h (List.mem_cons_of_mem _ h')
        · exact hv ▸ hnew
      have hxy : ¬ (u=x ∧ v=y) := by
        rintro ⟨hu,hv⟩
        rcases h with h | ⟨_,hl⟩
        · exact h (List.mem_cons.mpr (Or.inl hv.symm))
        · rw [hp.self hu] at hl
          simp at hl
      have hyx : ¬ (v=x ∧ u=y) := fun h' => hnew (h'.1.symm ▸ hp.origin)
      have hstep := (ih (Or.inl hy)).move he
      simpa [charge,hxy,hyx] using hstep

def shift (H : Nat → Snapshot n) (a : Nat) : Nat → Snapshot n :=
  fun j => H (a+j)

def flip (H : Nat → Snapshot n) (m : Nat) : Nat → Snapshot n :=
  fun j => H (m+1-j)

theorem Route.transport {k : Nat} (hr : Route H c s k x w)
    (K : Nat → Snapshot n)
    (h : ∀ j, j < k → ∀ u v, H (j+1) u v → K (j+1) u v) : Route K c s k x w := by
  induction hr with
  | start => exact Route.start
  | @wait j u a _ ih => exact (ih (fun l hl => h l (by omega))).wait
  | @move j u v a _ he ih =>
      exact (ih (fun l hl => h l (by omega))).move (h j (by omega) _ _ he)

theorem Route.append {k m : Nat} {a : Int} (hp : Route H c s k x w)
    (hq : Route (shift H k) c x m y a) : Route H c s (k+m) y (w+a) := by
  induction hq with
  | start => simpa using hp
  | wait _ ih => exact ih.wait
  | @move j u v b _ he ih =>
      rw [← Int.add_assoc]
      exact ih.move he

theorem Route.split {k m : Nat} (hr : Route H c s (k+m) x w) :
    ∃ (v : Fin n) (a b : Int), Route H c s k v a ∧
      Route (shift H k) c v m x b ∧ a+b = w := by
  induction m generalizing x w with
  | zero => exact ⟨x,w,0,hr,Route.start,by omega⟩
  | succ m ih =>
      cases hr with
      | wait hp =>
          obtain ⟨v,a,b,h1,h2,hsum⟩ := ih hp
          exact ⟨v,a,b,h1,h2.wait,hsum⟩
      | @move j u v a hp he =>
          obtain ⟨z,l,r,h1,h2,hsum⟩ := ih hp
          exact ⟨z,l,r+c u x,h1,h2.move he,by omega⟩

theorem Route.reverse (hsk : skew c) {k : Nat} (hr : Route H c s k x w)
    (hs : ∀ j, j < k → Simple (H (j+1))) : Route (flip H k) c x k s (-w) := by
  induction hr with
  | start => simpa using (Route.start (H := flip H 0) (c := c) (s := s))
  | @wait j u a _ ih =>
      have h1 : Route (flip H (j+1)) c u 1 u 0 := Route.start.wait
      have h2 := ih (fun l hl => hs l (by omega))
      have h3 := h2.transport (shift (flip H (j+1)) 1) (by
        intro l hl x y he
        simp only [shift,flip] at *
        rw [show j+1+1-(1+(l+1)) = j+1-(l+1) by omega]
        exact he)
      have hr := h1.append h3
      rw [Nat.add_comm 1,Int.zero_add] at hr
      exact hr
  | @move j u v a _ he ih =>
      have hback : flip H (j+1) 1 v u := by
        simp only [flip,Nat.add_sub_cancel]
        exact (hs j (by omega)).2 _ _ he
      have h1 := (Route.start (H := flip H (j+1)) (c := c) (s := v)).move hback
      have h2 := ih (fun l hl => hs l (by omega))
      have h3 := h2.transport (shift (flip H (j+1)) 1) (by
        intro l hl x y he'
        simp only [shift,flip] at *
        rw [show j+1+1-(1+(l+1)) = j+1-(l+1) by omega]
        exact he')
      have hr := h1.append h3
      have hsum : 0 + c v u + -a = -(a + c u v) := by
        have := hsk u v
        omega
      rw [Nat.add_comm 1,hsum] at hr
      exact hr


theorem route_clockwise (i : Fin L)
    (hr : Route (fun j => g (slot i true j)) c x (L-1) y 0)
    (he : g i y x) (hsk : skew c) (hs : ∀ t, Simple (g t))
    (ha : ¬ Chronological g) : c y x = 0 := by
  let k := L-1-i.val
  have heq : L-1 = k+i.val := by simp only [k]; omega
  rw [heq] at hr
  obtain ⟨z,a,b,h1,h2,hsum⟩ := Route.split (k := k) (m := i.val) hr
  have early : Route (linear g) c z i.val y b := by
    refine h2.transport _ ?_
    intro j hj u v huv
    have hslot : (slot i true (k+(j+1))).val = j := by
      have := slot_cw i (k+(j+1)) (by omega)
      omega
    exact ⟨slot i true (k+(j+1)),by rw [hslot],huv⟩
  have late : Route (shift (linear g) (i.val+1)) c x k z a := by
    refine h1.transport _ ?_
    intro j hj u v huv
    have hslot : (slot i true (j+1)).val = i.val+(j+1) := by
      have := slot_cw i (j+1) (by omega)
      omega
    exact ⟨slot i true (j+1),by omega,huv⟩
  have edge : linear g (i.val+1) y x := ⟨i,rfl,he⟩
  have closed := (early.move edge).append late
  have := closed.zero (linear_simple hs) (chrono_safe ha) hsk
  omega

theorem slot_flip (i : Fin L) (j : Nat) (hj : j < L-1) :
    slot i false (L-1+1-(j+1)) = slot i true (j+1) := by
  apply Fin.ext
  have := slot_ccw i (L-1+1-(j+1)) (by omega)
  have := slot_cw i (j+1) (by omega)
  omega

theorem cycle_iff (hs : ∀ t, Simple (g t)) : Cycle g ↔ Chronological g := by
  constructor
  · rintro ⟨i,u,v,d,p,he,hp,hlen⟩
    apply Classical.byContradiction
    intro ha
    have hne : u ≠ v := by
      intro h
      subst v
      exact (hs i).1 u he
    have hr := hp.uncharged (y := v) (Or.inr ⟨rfl,hlen⟩)
    cases d with
    | true =>
        have hz := route_clockwise i hr ((hs i).2 u v he) (skew_charge u v) hs ha
        simp [charge,hne,Ne.symm hne] at hz
    | false =>
        have hback := hr.reverse (skew_charge u v) (fun j _ => hs _)
        have hfor : Route (fun j => g (slot i true j)) (charge u v) v (L-1) u 0 := by
          have hr' := hback.transport (fun j => g (slot i true j)) (by
            intro j hj a b hab
            rw [← slot_flip i j hj]
            exact hab)
          simpa using hr'
        have hz := route_clockwise i hfor he (skew_charge u v) hs ha
        simp [charge,hne,Ne.symm hne] at hz
  · rintro ⟨k,u,v,p,hp,he,hlen⟩
    exact Classical.byContradiction (fun h => no_close h hs hp he hlen)

/-- Main equivalence from strictly increasing linear times. -/
theorem chronological_decision (hs : ∀ t, Simple (g t)) (hc : ∀ t, Connected (g t))
    (ha : ¬ Chronological g) (s : Fin n) :
    Explores g s ↔
      (L ≤ n ∧ CappedShort n L (buffer (linear g) s) (commonBuffer (linear g))) ∨
      (n+1 ≤ L ∧ LongAccept g s) :=
  decision hs hc (fun h => ha ((cycle_iff hs).mp h)) s

theorem chronological_rigidity (hn : 0 < n) (hl : n+1 ≤ L)
    (hs : ∀ t, Simple (g t)) (hc : ∀ t, Connected (g t))
    (ha : ¬ Chronological g) (i j : Fin L) : g i = g j :=
  rigidity hn hl hs hc (fun h => ha ((cycle_iff hs).mp h)) i j


/-!
## A statement for an individual edge

The rest of the graph may have strict temporal cycles. Exclude only a
simple temporal cycle with xy as its distinguished edge. Two n-slot
subsequences differing at one position suffice to compare adjacent cuts.
-/

def AvoidsCycleAt (g : Fin L → Snapshot n) (x y : Fin n) : Prop :=
  ∀ (i : Fin L), g i x y → ∀ (d : Bool) (p : List (Fin n)),
    Path (fun k => g (slot i d k)) x (L-1) y p → 3 ≤ p.length → False

def Ordered (f : Fin W → Fin L) : Prop :=
  ∀ i j, i.val < j.val → (f i).val < (f j).val

theorem Ordered.le {f : Fin W → Fin L} (hf : Ordered f) (i j : Fin W)
    (h : i.val ≤ j.val) : (f i).val ≤ (f j).val := by
  by_cases he : i.val = j.val
  · rw [Fin.ext he]; omega
  · exact Nat.le_of_lt (hf i j (by omega))

theorem Ordered.lt_iff {f : Fin W → Fin L} (hf : Ordered f) (i j : Fin W) :
    (f i).val < (f j).val ↔ i.val < j.val := by
  constructor
  · intro h
    by_cases h' : j.val ≤ i.val
    · have := hf.le j i h'
      omega
    · omega
  · exact hf i j

def gap (i : Fin L) (d : Bool) (j : Fin L) : Nat :=
  if d then
    if i.val ≤ j.val then j.val - i.val else j.val + L - i.val
  else
    if j.val ≤ i.val then i.val - j.val else i.val + L - j.val

theorem gap_lt (i : Fin L) (d : Bool) (j : Fin L) : gap i d j < L := by
  cases d <;> simp only [gap,Bool.false_eq_true,ite_true,ite_false] <;> split <;> omega

theorem slot_gap (i : Fin L) (d : Bool) (j : Fin L) :
    slot i d (gap i d j) = j := by
  apply Fin.ext
  have h := gap_lt i d j
  cases d with
  | false =>
      have h' := slot_ccw i (gap i false j) (by omega)
      have hval : gap i false j =
          if j.val ≤ i.val then i.val - j.val else i.val + L - j.val := rfl
      split at hval <;> omega
  | true =>
      have h' := slot_cw i (gap i true j) (by omega)
      have hval : gap i true j =
          if i.val ≤ j.val then j.val - i.val else j.val + L - i.val := rfl
      split at hval <;> omega

theorem gap_slot (i : Fin L) (d : Bool) (k : Nat) (hk : k < L) :
    gap i d (slot i d k) = k := by
  cases d with
  | false =>
      have := slot_ccw i k (by omega)
      simp only [gap,Bool.false_eq_true,ite_false]
      split <;> omega
  | true =>
      have := slot_cw i k (by omega)
      simp only [gap,ite_true]
      split <;> omega

theorem Ordered.gap_lt {f : Fin W → Fin L} (hf : Ordered f)
    (i a b : Fin W) (d : Bool) (h : gap i d a < gap i d b) :
    gap (f i) d (f a) < gap (f i) d (f b) := by
  have := hf.lt_iff i a
  have := hf.lt_iff a i
  have := hf.lt_iff i b
  have := hf.lt_iff b i
  have := hf.lt_iff a b
  have := hf.lt_iff b a
  cases d <;> simp only [gap,Bool.false_eq_true,ite_true,ite_false] at * <;>
    split at h <;> split at h <;> split <;> split <;> omega

theorem AvoidsCycleAt.subseq (ha : AvoidsCycleAt g x y)
    (f : Fin W → Fin L) (hf : Ordered f) :
    AvoidsCycleAt (fun i => g (f i)) x y := by
  intro i hi d p hp hlen
  have hi' := i.isLt
  let r := fun j : Nat => if j < W then gap (f i) d (f (slot i d j)) else L + j
  have hr (j : Nat) : r j < r (j+1) := by
    by_cases hj : j+1 < W
    · simp only [r,ite_eq_left hj,ite_eq_left (show j < W by omega)]
      apply hf.gap_lt
      rw [gap_slot _ _ _ (by omega),gap_slot _ _ _ hj]
      omega
    · by_cases hj' : j < W
      · simp only [r,ite_eq_left hj',ite_eq_right hj]
        have := gap_lt (f i) d (f (slot i d j))
        omega
      · simp only [r,ite_eq_right hj',ite_eq_right hj]
        omega
  have hact (j : Nat) (hj : j < W-1) :
      g (f (slot i d (j+1))) = g (slot (f i) d (r (j+1))) := by
    simp only [r,ite_eq_left (show j+1 < W by omega),slot_gap]
  have hpath := hp.retime (fun k => g (slot (f i) d k)) r hr hact
  have hle : r (W-1) ≤ L-1 := by
    simp only [r,ite_eq_left (show W-1 < W by omega)]
    have := gap_lt (f i) d (f (slot i d (W-1)))
    omega
  exact ha (f i) hi d p (hpath.delay hle) hlen

/-- A matched position with its actual earlier reached set. -/
theorem detailed_match (hl : n ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : AvoidsCycleAt g x y)
    (i : Fin L) (hi : g i x y) :
    ∃ (t : Fin L) (a : Nat) (A : Fin n → Prop),
      g t x y ∧ 0 < a ∧ a ≤ n-1 ∧ size A = a ∧ slot i true a = t ∧
      Cut (g t) x y A ∧ A = flood (fun j => g (slot i true j)) x y (a-1) := by
  let H := fun j => g (slot i true j)
  have hne : x ≠ y := by
    intro h
    subst y
    exact (hs i).1 x hi
  have hstop : ¬ flood H x y (n-1) y := by
    intro hf
    obtain ⟨p,hp,_,_,_,hlen⟩ :=
      flood_path hne (flood_mono (l := L-1) (by omega) hf)
    exact ha i hi true p hp (hlen rfl)
  obtain ⟨a,A,hpos,hsize,heq,he,hcut,hreach⟩ :=
    flood_stall H x y (fun k => hc (slot i true k)) hstop
  exact ⟨_,a,A,he,hpos,hsize,heq,rfl,hcut,hreach⟩

theorem edge_next (hl : n ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : AvoidsCycleAt g x y)
    (i : Fin L) (hi : g i x y) :
    ∃ t, g t x y ∧ Match g x y true i t := by
  obtain ⟨t,a,A,ht,_,ha',hsize,hslot,hcut,_⟩ := detailed_match hl hs hc ha i hi
  exact ⟨t,ht,A,hcut,by omega,by rw [hsize,hslot]⟩

theorem edge_bridge (hl : n ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : AvoidsCycleAt g x y)
    (t : Fin L) (ht : g t x y) : ∃ A, Cut (g t) x y A := by
  obtain ⟨_,_,A,hcut,_,_⟩ := onto (E := fun i => g i x y) (Match g x y true)
    (edge_next hl hs hc ha) (match_injective hl hs hc true) t ht
  exact ⟨A,hcut⟩

/-- An everywhere-defined relation with unique preimages on the finite
occurrence set is single-valued too. Otherwise one target could be
removed and the restricted relation would still have to cover it. -/
theorem edge_unique (hl : n ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : AvoidsCycleAt g x y)
    {i t u : Fin L} (ht : g t x y) (hu : g u x y)
    (h : Match g x y true i t) (h' : Match g x y true i u) : u = t := by
  apply Classical.byContradiction
  intro hne
  let R := fun j v => Match g x y true j v ∧ v ≠ u
  have hex (j : Fin L) (hj : g j x y) : ∃ v, g v x y ∧ R j v := by
    obtain ⟨v,hv,hm⟩ := edge_next hl hs hc ha j hj
    by_cases heq : v = u
    · subst v
      have hji := match_injective hl hs hc true j i u hm h'
      subst j
      exact ⟨t,ht,h,Ne.symm hne⟩
    · exact ⟨v,hv,hm,heq⟩
  obtain ⟨_,_,_,hfalse⟩ := onto (E := fun v => g v x y) R hex
    (fun j k v hj hk => match_injective hl hs hc true j k v hj.1 hk.1) u hu
  exact hfalse rfl

theorem flood_congr (H K : Nat → Snapshot n) (x y : Fin n) (k : Nat)
    (h : ∀ j, 1 ≤ j → j ≤ k → H j = K j) : flood H x y k = flood K x y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have he := h (k+1) (by omega) (by omega)
      have hi := ih (fun j hj h' => h j hj (by omega))
      funext v
      simp only [flood,hi,he]

/-- Change just one snapshot of an n-round schedule. If the distinguished
edge occurs there, the changed schedule must contain it with exactly the
same cut, provided both schedules exclude cycles through this edge. -/
theorem replace_one {f g : Fin n → Snapshot n} (t : Fin n)
    (hf : ∀ j, Simple (f j)) (hg : ∀ j, Simple (g j))
    (hf' : ∀ j, Connected (f j)) (hg' : ∀ j, Connected (g j))
    (hfa : AvoidsCycleAt f x y) (hga : AvoidsCycleAt g x y)
    (heq : ∀ j, j ≠ t → f j = g j) (ht : f t x y) :
    g t x y ∧ ∃ A, Cut (f t) x y A ∧ Cut (g t) x y A := by
  obtain ⟨i,hi,hit⟩ := onto (E := fun i => f i x y) (Match f x y true)
    (edge_next (Nat.le_refl n) hf hf' hfa)
    (match_injective (Nat.le_refl n) hf hf' true) t ht
  obtain ⟨r,a,A,hr,hpos,hsize,hA,hslot,hcut,hreach⟩ :=
    detailed_match (Nat.le_refl n) hf hf' hfa i hi
  have hir : Match f x y true i r := ⟨A,hcut,by omega,by rw [hA,hslot]⟩
  have hrt := edge_unique (Nat.le_refl n) hf hf' hfa ht hr hit hir
  rw [hrt] at hcut hslot
  have hne : i ≠ t := by
    have := slot_cw i a (by omega)
    omega
  have hi' : g i x y := by rw [← heq i hne]; exact hi
  obtain ⟨u,b,B,hu,hpos',hsize',hB,hslot',hcut',hreach'⟩ :=
    detailed_match (Nat.le_refl n) hg hg' hga i hi'
  have hut : u = t := by
    by_cases h : u = t
    · exact h
    · rw [← heq u h] at hu hcut'
      have hiu : Match f x y true i u := ⟨B,hcut',by omega,by rw [hB,hslot']⟩
      exact edge_unique (Nat.le_refl n) hf hf' hfa ht hu hit hiu
  rw [hut] at hcut' hu hslot'
  have ha : a = b := by
    have h1 := slot_cw i a (by omega)
    have h2 := slot_cw i b (by omega)
    omega
  rw [← ha] at hreach'
  have he : A = B := by
    rw [hreach,hreach']
    apply flood_congr
    intro j hj hj'
    apply heq
    have h1 := slot_cw i a (by omega)
    have h2 := slot_cw i j (by omega)
    omega
  rw [← he] at hcut'
  exact ⟨hu,A,hcut,hcut'⟩

/-- Two ordered subsequences selecting an adjacent pair in turn and
otherwise coinciding. -/
theorem adjacent_orders (hn : 0 < n) (hl : n+1 ≤ L)
    (u v : Fin L) (huv : u.val+1 = v.val) :
    ∃ (t : Fin n) (f g : Fin n → Fin L), Ordered f ∧ Ordered g ∧
      f t = u ∧ g t = v ∧ ∀ j, j ≠ t → f j = g j := by
  let b := min u.val (L-(n+1))
  have hb : b+n+1 ≤ L := by simp only [b]; omega
  have hbu : b ≤ u.val := by simp only [b]; omega
  let t : Fin n := ⟨u.val-b,by simp only [b]; omega⟩
  let f : Fin n → Fin L := fun j =>
    ⟨b+j.val+(if t.val < j.val then 1 else 0),by split <;> omega⟩
  let g : Fin n → Fin L := fun j =>
    ⟨b+j.val+(if t.val ≤ j.val then 1 else 0),by split <;> omega⟩
  refine ⟨t,f,g,?_,?_,?_,?_,?_⟩
  · intro j k hjk
    simp only [f]
    split <;> split <;> omega
  · intro j k hjk
    simp only [g]
    split <;> split <;> omega
  · apply Fin.ext
    simp only [f,t]
    split <;> omega
  · apply Fin.ext
    simp only [g,t]
    split <;> omega
  · intro j hj
    apply Fin.ext
    simp only [f,g]
    split <;> split <;> omega

theorem same_neighbor_cut (hl : n+1 ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : AvoidsCycleAt g x y)
    (u v : Fin L) (huv : u.val+1 = v.val ∨ v.val+1 = u.val) (hu : g u x y) :
    g v x y ∧ ∃ A, Cut (g u) x y A ∧ Cut (g v) x y A := by
  have hn := Nat.zero_lt_of_lt x.isLt
  have orders : ∃ (t : Fin n) (p q : Fin n → Fin L), Ordered p ∧ Ordered q ∧
      p t = u ∧ q t = v ∧ ∀ j, j ≠ t → p j = q j := by
    rcases huv with h | h
    · exact adjacent_orders hn hl u v h
    · obtain ⟨t,p,q,hp,hq,hv,hu',heq⟩ := adjacent_orders hn hl v u h
      exact ⟨t,q,p,hq,hp,hu',hv,fun j hj => (heq j hj).symm⟩
  obtain ⟨t,p,q,hp,hq,hpu,hqv,heq⟩ := orders
  subst u
  subst v
  exact replace_one (f := fun j => g (p j)) (g := fun j => g (q j)) t
    (fun j => hs _) (fun j => hs _) (fun j => hc _) (fun j => hc _)
    (ha.subseq p hp) (ha.subseq q hq) (fun j hj => congrArg g (heq j hj)) hu

theorem propagate (P : Fin L → Prop)
    (step : ∀ i j : Fin L, i.val+1 = j.val ∨ j.val+1 = i.val → P i → P j)
    (i : Fin L) (hi : P i) : ∀ j, P j := by
  intro j
  have aux (k : Nat) (r : Fin L) (hr : P r)
      (hk : r.val ≤ j.val + k ∧ j.val ≤ r.val + k) : P j := by
    induction k generalizing r with
    | zero =>
        have he : r = j := Fin.ext (by omega)
        exact he ▸ hr
    | succ k ih =>
        by_cases he : r = j
        · exact he ▸ hr
        by_cases hlt : r.val < j.val
        · let u : Fin L := ⟨r.val+1,by omega⟩
          exact ih u (step r u (Or.inl rfl) hr) (by simp only [u]; omega)
        · let u : Fin L := ⟨r.val-1,by omega⟩
          exact ih u (step r u (Or.inr (by simp only [u]; omega)) hr)
            (by simp only [u]; omega)
  exact aux L i hi (by omega)

def footprint (g : Fin L → Snapshot n) : Snapshot n :=
  fun u v => ∃ j, g j u v

/-- All occurrences of an edge lying on no strict temporal cycle
share one bridge cut, and every snapshot contains the edge. -/
theorem common_bridge (hl : n+1 ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (ha : AvoidsCycleAt g x y)
    (he : footprint g x y) :
    (∀ t, g t x y) ∧ ∃ A, Cut (footprint g) x y A := by
  obtain ⟨i,hi⟩ := he
  have hn := x.isLt
  have hadj : ∃ v : Fin L, i.val+1 = v.val ∨ v.val+1 = i.val := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩,Or.inl (by simp [h])⟩
    · exact ⟨⟨i.val-1,by omega⟩,Or.inr (by simp; omega)⟩
  obtain ⟨v,hv⟩ := hadj
  obtain ⟨_,A,hA,_⟩ := same_neighbor_cut hl hs hc ha i v hv hi
  let P := fun t => g t x y ∧ Cut (g t) x y A
  have step (u v : Fin L) (h : u.val+1 = v.val ∨ v.val+1 = u.val) (hu : P u) :
      P v := by
    obtain ⟨hv',B,hBu,hBv⟩ := same_neighbor_cut hl hs hc ha u v h hu.1
    have := hBu.equal (hs u) (hc u) hu.2
    exact ⟨hv',this ▸ hBv⟩
  have hall := propagate P step i ⟨hi,hA⟩
  refine ⟨fun t => (hall t).1,A,hA.inside,hA.outside,?_⟩
  rintro a b ha hb ⟨t,ht⟩
  exact (hall t).2.unique a b ha hb ht

/-- A simple path from x that has not visited y cannot yet have left
the x-side of a fixed bridge xy. -/
theorem Path.inside_cut {k : Nat} {p : List (Fin n)} {A : Fin n → Prop}
    {v : Fin n} (hp : Path H x k v p) (h : ∀ j, Cut (H j) x y A)
    (hy : y ∉ p) : A v := by
  induction hp with
  | start => exact (h 0).inside
  | wait _ ih => exact ih hy
  | @move j u v q _ he _ ih =>
      have hu := ih (fun h' => hy (List.mem_cons_of_mem _ h'))
      by_cases hv : A v
      · exact hv
      have hvy := ((h (j+1)).unique u v hu hv he).2
      exact False.elim (hy (List.mem_cons.mpr (Or.inl hvy.symm)))

theorem Path.ends_across {k : Nat} {p : List (Fin n)} {A : Fin n → Prop}
    {v : Fin n} (hp : Path H x k v p) (h : ∀ j, Cut (H j) x y A)
    (hv : v = y) : p.length ≤ 2 := by
  induction hp with
  | start => simp
  | wait _ ih => exact ih hv
  | @move j u v q hp he hnew _ =>
      have hy : y ∉ q := hv ▸ hnew
      have hu := hp.inside_cut h hy
      have hv' : ¬ A v := fun h' => (h 0).outside (hv ▸ h')
      have hux := ((h (j+1)).unique u v hu hv' he).1
      rw [hp.self hux]
      simp

/-- Edgewise classification with no assumptions about strict cycles
elsewhere in the temporal graph. -/
theorem edgewise (hl : n+1 ≤ L) (hs : ∀ t, Simple (g t))
    (hc : ∀ t, Connected (g t)) (he : footprint g x y) :
    AvoidsCycleAt g x y ↔ ∃ A, Cut (footprint g) x y A := by
  constructor
  · exact fun ha => (common_bridge hl hs hc ha he).2
  · rintro ⟨A,hcut⟩ i _ d p hp hlen
    have h : ∀ j, Cut (g (slot i d j)) x y A := by
      intro j
      refine ⟨hcut.inside,hcut.outside,?_⟩
      intro u v hu hv huv
      exact hcut.unique u v hu hv ⟨_,huv⟩
    have := hp.ends_across h rfl
    omega

/- Dependency audit for the full development. -/
#print axioms Cut.compl
#print axioms Cut.subset
#print axioms Cut.equal
#print axioms in_members
#print axioms members_nodup
#print axioms size_mono
#print axioms size_strict
#print axioms size_all
#print axioms size_compl
#print axioms onto
#print axioms critical_stall
#print axioms slot_cw
#print axioms slot_ccw
#print axioms slot_injective
#print axioms slot_pair
#print axioms flood_mono
#print axioms flood_source
#print axioms flood_path
#print axioms flood_stall
#print axioms next_match
#print axioms match_injective
#print axioms prev_match
#print axioms bridge
#print axioms period
#print axioms prev_one
#print axioms down
#print axioms window
#print axioms expand_step
#print axioms expand_le
#print axioms expand_slot
#print axioms Path.delay
#print axioms Path.retime
#print axioms restrict_acyclic
#print axioms rigidity
#print axioms linear_simple
#print axioms no_close
#print axioms Path.head
#print axioms Path.origin
#print axioms Path.ends
#print axioms Path.long
#print axioms safe_linear
#print axioms Traces.fresh
#print axioms join_same
#print axioms join_size
#print axioms singleton_size
#print axioms covers
#print axioms Walk.current
#print axioms Walk.bound
#print axioms Traces.start
#print axioms Traces.wait
#print axioms Traces.advance
#print axioms Traces.excursion
#print axioms Walk.wait
#print axioms Walk.outAndBack
#print axioms State.sound
#print axioms Pending.sound
#print axioms Valid.lift
#print axioms Fresh.current
#print axioms Fresh.valid
#print axioms Fresh.traces
#print axioms Fresh.state
#print axioms Walk.full
#print axioms Fresh.repeat
#print axioms Spent.advance
#print axioms Walk.once
#print axioms short_correct
#print axioms Three.lift
#print axioms Represents.trans
#print axioms Represents.union
#print axioms Represents.exists_iff
#print axioms Represents.avoid
#print axioms Represents.avoid_one
#print axioms jump_compression
#print axioms finish_compression
#print axioms Walk.transport
#print axioms Walk.delay
#print axioms Walk.earlier
#print axioms Walk.hasDistance
#print axioms Walk.shortest
#print axioms Cut.preserves
#print axioms Cut.crossing
#print axioms Walk.lower
#print axioms join_commute
#print axioms Walk.insertPair
#print axioms Walk.fill
#print axioms long_correct
#print axioms correct
#print axioms generate_represents
#print axioms table_represents
#print axioms cap_iff
#print axioms capped_correct
#print axioms choose_cap
#print axioms cap_spec
#print axioms prior_only
#print axioms buffer_spec
#print axioms decision
#print axioms chrono_safe
#print axioms skew_charge
#print axioms Reduced.traces
#print axioms Reduced.origin
#print axioms Reduced.pop
#print axioms Route.reduce
#print axioms Route.zero
#print axioms Path.self
#print axioms Path.uncharged
#print axioms Route.transport
#print axioms Route.append
#print axioms Route.split
#print axioms Route.reverse
#print axioms route_clockwise
#print axioms slot_flip
#print axioms cycle_iff
#print axioms chronological_decision
#print axioms chronological_rigidity
#print axioms Ordered.le
#print axioms Ordered.lt_iff
#print axioms gap_lt
#print axioms slot_gap
#print axioms gap_slot
#print axioms Ordered.gap_lt
#print axioms AvoidsCycleAt.subseq
#print axioms detailed_match
#print axioms edge_next
#print axioms edge_bridge
#print axioms edge_unique
#print axioms flood_congr
#print axioms replace_one
#print axioms adjacent_orders
#print axioms same_neighbor_cut
#print axioms propagate
#print axioms common_bridge
#print axioms Path.inside_cut
#print axioms Path.ends_across
#print axioms edgewise

/-!
## Sharpness

The cycle is numbered from zero. At an odd order n the missing edge
in round t is numbered 3t modulo n. At an even order it is 0 for even t
and 2 for odd t. All modular calculations below use bounded representatives.
-/
namespace Sharp

def Fwd (x y : Fin n) : Prop := y.val = x.val+1 ∨ y.val+n = x.val+1
def Along (d : Bool) (x y : Fin n) : Prop :=
  if d then Fwd x y else Fwd y x
def Missing (t e : Fin n) : Prop :=
  if n % 2 = 0 then e.val = 2 * (t.val % 2)
  else e.val = 3*t.val ∨ e.val+n = 3*t.val ∨ e.val+2*n = 3*t.val

def ring (t : Fin n) : Snapshot n :=
  fun x y => (Fwd x y ∧ ¬ Missing t x) ∨ (Fwd y x ∧ ¬ Missing t y)

theorem advance (x : Fin n) (d : Bool) (k : Nat) (hk : k < n) :
    Along d (slot x d k) (slot x d (k+1)) := by
  cases d
  · have := slot_ccw x k (by omega)
    have := slot_ccw x (k+1) hk
    simp only [Along,Fwd,Bool.false_eq_true,ite_false]
    omega
  · have := slot_cw x k (by omega)
    have := slot_cw x (k+1) hk
    simp only [Along,Fwd,ite_true]
    omega

theorem along_unique {d : Bool} {z : Fin n} (h : Along d x y) (h' : Along d x z) :
    y = z := by
  apply Fin.ext
  cases d <;> simp only [Along,Fwd,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem prior_unique {d : Bool} {z : Fin n} (h : Along d y x) (h' : Along d z x) :
    y = z := by
  apply Fin.ext
  cases d <;> simp only [Along,Fwd,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem missing_unique {t : Fin n} (h : Missing t x) (h' : Missing t y) : x = y := by
  apply Fin.ext
  unfold Missing at *
  split at h <;> split at h' <;> omega

theorem boundary (A : Fin n → Prop) (hi : ∃ i, A i) (hj : ∃ j, ¬ A j) :
    ∃ x y, A x ∧ ¬ A y ∧ Fwd x y := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,hj⟩ := hj
  apply Classical.byContradiction
  intro hn
  have hall (k : Nat) (hk : k < n) : A (slot i true k) := by
    induction k with
    | zero =>
        have he : slot i true 0 = i := by
          have h := slot_cw i 0 (by omega)
          exact Fin.ext (by omega)
        exact he.symm ▸ hi
    | succ k ih =>
        exact Classical.byContradiction fun h =>
          hn ⟨_,_,ih (by omega),h,advance i true k (by omega)⟩
  have := hall (gap i true j) (gap_lt _ _ _)
  rw [slot_gap] at this
  exact hj this

theorem connected (t : Fin n) : Connected (ring t) := by
  intro A hi hj
  obtain ⟨a,b,ha,hb,hab⟩ := boundary A hi hj
  by_cases h : Missing t a
  · obtain ⟨i,hi'⟩ := hi
    obtain ⟨u,v,hu,hv,huv⟩ := boundary (fun v => ¬ A v) hj ⟨i,fun h => h hi'⟩
    have hu' : ¬ Missing t u := fun h' => hu ((missing_unique h h') ▸ ha)
    exact ⟨v,u,Classical.byContradiction hv,hu,Or.inr ⟨huv,hu'⟩⟩
  · exact ⟨a,b,ha,hb,Or.inl ⟨hab,h⟩⟩

theorem simple (hn : 4 ≤ n) (t : Fin n) : Simple (ring t) := by
  constructor
  · intro v h
    rcases h with ⟨hf,_⟩ | ⟨hf,_⟩ <;> unfold Fwd at hf <;> omega
  · exact fun _ _ h => h.symm

theorem to_edge {d : Bool} {t : Fin n} (h : ring t x y) :
    Along d x y ∨ Along d y x := by
  rcases h with ⟨hf,_⟩ | ⟨hf,_⟩ <;> cases d <;>
    simp only [Along,Bool.false_eq_true,ite_false,ite_true] <;> first | left; exact hf | right; exact hf

theorem half (hn : n % 2 ≠ 0) (a : Nat) (ha : a < n) :
    ∃ t : Fin n, 2*t.val = a ∨ 2*t.val = a+n := by
  by_cases he : a % 2 = 0
  · exact ⟨⟨a/2, by omega⟩,Or.inl (by simp; omega)⟩
  · exact ⟨⟨(a+n)/2, by omega⟩,Or.inr (by simp; omega)⟩

theorem blocked_cw (hn : 4 ≤ n) (x : Fin n) :
    ∃ t : Fin n, Missing t (slot x true t.val) := by
  by_cases hp : n % 2 = 0
  · let t : Fin n := ⟨if x.val = 0 then 0 else
        if x.val % 2 = 0 then n-x.val else if x.val = 1 then 1 else n+2-x.val,
        by split <;> first | omega | split <;> first | omega | split <;> omega⟩
    refine ⟨t,?_⟩
    have h := slot_cw x t.val (by omega)
    have hv : t.val = (if x.val = 0 then 0 else
        if x.val % 2 = 0 then n-x.val else if x.val = 1 then 1 else n+2-x.val) := rfl
    simp only [Missing,ite_eq_left hp]
    split at hv <;> first | omega | split at hv <;> first | omega | split at hv <;> omega
  · obtain ⟨t,h⟩ := half hp x.val x.isLt
    refine ⟨t,?_⟩
    have := slot_cw x t.val (by omega)
    simp only [Missing,ite_eq_right hp]
    omega

theorem blocked_ccw (hn : 4 ≤ n) (x : Fin n) :
    ∃ t : Fin n, Missing t (slot x false (t.val+1)) := by
  let a := if x.val = 0 then n-1 else x.val-1
  have ha : a < n := by simp only [a]; split <;> omega
  have ha' : a+1 = x.val ∨ a+1 = x.val+n := by simp only [a]; split <;> omega
  by_cases hp : n % 2 = 0
  · let t : Fin n := ⟨if a % 2 = 0 then a else if a = 1 then n-1 else a-2,
        by split <;> first | omega | split <;> omega⟩
    refine ⟨t,?_⟩
    have h := slot_ccw x (t.val+1) (by omega)
    have hv : t.val = (if a % 2 = 0 then a else if a = 1 then n-1 else a-2) := rfl
    simp only [Missing,ite_eq_left hp]
    split at hv <;> first | omega | split at hv <;> omega
  · obtain ⟨u,hu⟩ := half hp a ha
    obtain ⟨t,ht⟩ := half hp u.val u.isLt
    refine ⟨t,?_⟩
    have := slot_ccw x (t.val+1) (by omega)
    simp only [Missing,ite_eq_right hp]
    omega

def Runs (s : Fin n) (d : Bool) (k : Nat) : Prop :=
  ∀ t : Fin n, t.val < k → ring t (slot s d t.val) (slot s d (t.val+1))

theorem not_runs (hn : 4 ≤ n) (s : Fin n) (d : Bool) : ¬ Runs s d n := by
  intro h
  cases d with
  | true =>
      obtain ⟨t,ht⟩ := blocked_cw hn s
      have hf : Fwd (slot s true t.val) (slot s true (t.val+1)) :=
        advance s true t.val t.isLt
      rcases h t t.isLt with ⟨_,hnm⟩ | ⟨hr,_⟩
      · exact hnm ht
      · unfold Fwd at hf hr
        omega
  | false =>
      obtain ⟨t,ht⟩ := blocked_ccw hn s
      have hf : Fwd (slot s false (t.val+1)) (slot s false t.val) :=
        advance s false t.val t.isLt
      rcases h t t.isLt with ⟨hr,_⟩ | ⟨_,hnm⟩
      · unfold Fwd at hf hr
        omega
      · exact hnm ht


theorem slot_zero (x : Fin n) (d : Bool) : slot x d 0 = x := by
  apply Fin.ext
  cases d
  · have := slot_ccw x 0 (by omega)
    omega
  · have := slot_cw x 0 (by omega)
    omega

theorem slot_full (x : Fin n) (d : Bool) : slot x d n = x := by
  apply Fin.ext
  cases d
  · have := slot_ccw x n (by omega)
    omega
  · have := slot_cw x n (by omega)
    omega

theorem slot_period (x : Fin n) (d : Bool) (k : Nat)
    (hk : k < n) (he : slot x d (k+1) = x) : k+1 = n := by
  cases d
  · have := slot_ccw x (k+1) hk
    omega
  · have := slot_cw x (k+1) hk
    omega

theorem Runs.snoc {k : Nat} {d : Bool} (hr : Runs x d k)
    (h : linear ring (k+1) (slot x d k) (slot x d (k+1))) : Runs x d (k+1) := by
  obtain ⟨i,hi,he⟩ := h
  intro t ht
  by_cases hlt : t.val < k
  · exact hr t hlt
  have heq : t = i := Fin.ext (by omega)
  have heq' : t.val = k := by omega
  rw [heq']
  rw [heq]
  exact he

/-- A simple path with an intended closing edge follows the direction
fixed by that edge. If it has as many moves as rounds, every edge of that
ordered prefix is present at the corresponding time. -/
theorem oriented {u v z : Fin n} {k : Nat} {p : List (Fin n)} {d : Bool}
    (hclose : Along d v u) (hp : Path (linear ring) u k z p)
    (hk : k < n) (hend : v ∉ p ∨ (z = v ∧ 3 ≤ p.length)) :
    ∃ m, p.length = m+1 ∧ m ≤ k ∧ z = slot u d m ∧
      (∀ a, Along d a z → a ∈ p ∨ (m = 0 ∧ a = v)) ∧ (m = k → Runs u d k) := by
  induction hp with
  | start =>
      refine ⟨0,rfl,by omega,(slot_zero u d).symm,?_,?_⟩
      · intro a ha
        exact Or.inr ⟨rfl,prior_unique ha hclose⟩
      · intro _ _ ht
        omega
  | @wait j a q _ ih =>
      obtain ⟨m,hm,hmj,hz,hprior,_⟩ := ih (by omega) hend
      exact ⟨m,hm,by omega,hz,hprior,fun h => False.elim (by omega)⟩
  | @move j a b q hp he hnew ih =>
      have hv : v ∉ q := by
        rcases hend with h | ⟨h,_⟩
        · exact fun h' => h (List.mem_cons_of_mem _ h')
        · exact h ▸ hnew
      obtain ⟨m,hm,hmj,hz,hprior,hr⟩ := ih (by omega) (Or.inl hv)
      have hd : Along d a b := by
        obtain ⟨i,_,ht⟩ := he
        rcases to_edge (d := d) ht with h | h
        · exact h
        rcases hprior b h with h | ⟨hm0,hbv⟩
        · exact False.elim (hnew h)
        · rcases hend with hv' | ⟨_,hl⟩
          · exact False.elim (hv' (List.mem_cons.mpr (Or.inl hbv.symm)))
          · rw [List.length_cons] at hl
            omega
      have hb : b = slot u d (m+1) := by
        apply along_unique hd
        rw [hz]
        exact advance u d m (by omega)
      refine ⟨m+1,by simp [hm],by omega,hb,?_,?_⟩
      · intro c hc
        have hca := prior_unique hc hd
        have hmem : a ∈ q := by
          have hd' := hp.head
          cases q with
          | nil => simp at hd'
          | cons u' l =>
              simp at hd'
              exact List.mem_cons.mpr (Or.inl hd'.symm)
        exact Or.inl (List.mem_cons_of_mem _ (hca.symm ▸ hmem))
      · intro h
        have h' : m = j := by omega
        subst m
        rw [hz,hb] at he
        exact (hr rfl).snoc he

theorem no_chronological (hn : 4 ≤ n) : ¬ Chronological (ring (n := n)) := by
  rintro ⟨k,u,v,p,hp,he,hlen⟩
  obtain ⟨i,hi,hi'⟩ := he
  have hk : k < n := by omega
  have hdir : ∃ d : Bool, Along d v u := by
    rcases hi' with ⟨h,_⟩ | ⟨h,_⟩
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨d,hd⟩ := hdir
  obtain ⟨m,_,hm,hv,_,hr⟩ := oriented hd hp hk (Or.inr ⟨rfl,hlen⟩)
  have hloop : slot u d (m+1) = u := by
    rw [hv] at hd
    exact along_unique (advance u d m (by omega)) hd
  have hperiod := slot_period u d m (by omega) hloop
  have hmk : m = k := by omega
  subst m
  have hrun := hr rfl
  have hedge : linear ring (k+1) (slot u d k) (slot u d (k+1)) := by
    rw [← hv,hloop]
    exact ⟨i,hi,hi'⟩
  have hc := hrun.snoc hedge
  rw [hperiod] at hc
  exact not_runs hn u d hc

theorem different (hn : 4 ≤ n) :
    ∃ i j : Fin n, ring i ≠ ring j := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hm : Missing i i := by
    unfold Missing
    split <;> simp [i]
  have hm' : ¬ Missing j i := by
    unfold Missing
    split <;> simp only [i,j] <;> omega
  have hf : Fwd i j := Or.inl rfl
  have hr : ¬ Fwd j i := by
    simp only [Fwd,i,j]
    omega
  have he : ring j i j := Or.inl ⟨hf,hm'⟩
  refine ⟨i,j,?_⟩
  intro h
  have hi : ring i i j := by rw [h]; exact he
  rcases hi with ⟨_,hmi⟩ | ⟨hr',_⟩
  · exact hmi hm
  · exact hr hr'

theorem full_ring (hn : 4 ≤ n) (x y : Fin n) :
    footprint ring x y ↔ Fwd x y ∨ Fwd y x := by
  have avail (z : Fin n) : ∃ t : Fin n, ¬ Missing t z := by
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    by_cases h : z.val = 0
    · refine ⟨j,?_⟩
      unfold Missing
      split <;> simp only [j] <;> omega
    · refine ⟨i,?_⟩
      unfold Missing
      split <;> simp only [i] <;> omega
  constructor
  · rintro ⟨t,⟨h,_⟩ | ⟨h,_⟩⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · obtain ⟨t,ht⟩ := avail x
      exact ⟨t,Or.inl ⟨h,ht⟩⟩
    · obtain ⟨t,ht⟩ := avail y
      exact ⟨t,Or.inr ⟨h,ht⟩⟩

theorem sharp (hn : 4 ≤ n) :
    ∃ g : Fin n → Snapshot n, (∀ t, Simple (g t)) ∧ (∀ t, Connected (g t)) ∧
      ¬ Chronological g ∧ (∃ i j, g i ≠ g j) ∧
      ∀ x y, footprint g x y ↔ Fwd x y ∨ Fwd y x :=
  ⟨ring,simple hn,connected,no_chronological hn,different hn,full_ring hn⟩

#print axioms full_ring
#print axioms advance
#print axioms along_unique
#print axioms prior_unique
#print axioms missing_unique
#print axioms boundary
#print axioms connected
#print axioms simple
#print axioms to_edge
#print axioms half
#print axioms blocked_cw
#print axioms blocked_ccw
#print axioms not_runs
#print axioms slot_zero
#print axioms slot_full
#print axioms slot_period
#print axioms Runs.snoc
#print axioms oriented
#print axioms no_chronological
#print axioms different
#print axioms sharp
end Sharp
end Temporal
