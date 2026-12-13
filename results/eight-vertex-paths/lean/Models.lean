import Std

/-! An exact check of the two extremal graph families.
A path is recorded in its order of traversal. All formulas therefore
have a factor two compared with counts up to reversal. -/
namespace PathModels

inductive Part where
  | core | ordinary | centre | tip
  deriving DecidableEq, Repr
open Part

def classes : List Part := [core, ordinary, centre, tip]

def edges (pairModel clique : Bool) : Part → Part → Bool
  | core, core => clique
  | core, tip | tip, core => pairModel
  | core, _ | _, core => true
  | centre, tip | tip, centre => true
  | _, _ => false

def canFollow {α : Type} (R : α → α → Bool) : Option α → α → Bool
  | none, _ => true
  | some x, y => R x y

section
variable {V : Type} [DecidableEq V]

/-- At each step choose a vertex compatible with the preceding vertex,
then remove it from the available list. Start with a list without repetitions. -/
def paths (E : V → V → Bool) : Nat → List V → Option V → List (List V)
  | 0, _, _ => [[]]
  | k+1, vs, prev => vs.flatMap fun x =>
      if canFollow E prev x then
        (paths E k (vs.erase x) (some x)).map (x :: ·)
      else []

def stock (label : V → Part) (vs : List V) (p : Part) : Nat :=
  (vs.map label).count p

def takeOne (m : Part → Nat) (x y : Part) : Nat :=
  m y - if x == y then 1 else 0

theorem stock_erase (label : V → Part) {x : V} {vs : List V} (hx : x ∈ vs) :
    stock label (vs.erase x) = takeOne (stock label vs) (label x) := by
  funext p
  have he := ((List.perm_cons_erase hx).map label).count_eq p
  rw [List.map_cons, List.count_cons] at he
  unfold takeOne stock
  omega

omit [DecidableEq V] in
theorem group (label : V → Part) (vs : List V) (f : Part → Nat) :
    (vs.map (fun x => f (label x))).sum =
      (classes.map (fun p => stock label vs p * f p)).sum := by
  induction vs with
  | nil => simp [stock, classes]
  | cons x vs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases h : label x <;>
      simp [classes, stock, List.count_cons, h, Nat.add_mul] <;> omega
end

abbrev Caps := Part → Option Nat

def quotas (pairModel : Bool) : Caps
  | core => some 3
  | ordinary => none
  | centre => some 1
  | tip => if pairModel then some 1 else none

def reduce (b : Caps) (x y : Part) : Option Nat :=
  (b y).map fun n => n - if x == y then 1 else 0

def Within (m : Part → Nat) (b : Caps) : Prop :=
  ∀ p u, b p = some u → m p ≤ u

theorem reduce_valid {m : Part → Nat} {b : Caps} (h : Within m b) (x : Part) :
    Within (takeOne m x) (reduce b x) := by
  intro p u hu
  unfold reduce at hu
  cases hbp : b p with
  | none => simp [hbp] at hu
  | some n =>
    simp [hbp] at hu
    subst u
    simp only [takeOne, beq_iff_eq]
    exact Nat.sub_le_sub_right (h p n hbp) _

/-- Only bound the small classes. Ordinary vertices can repeat as a
label, and the final weight handles any shortage of actual vertices. -/
def words (R : Part → Part → Bool) : Nat → Caps → Option Part → List (List Part)
  | 0, _, _ => [[]]
  | k+1, b, prev => classes.flatMap fun p =>
      if b p = some 0 then []
      else if canFollow R prev p then
        (words R k (reduce b p) (some p)).map (p :: ·)
      else []

def weight (m : Part → Nat) : List Part → Nat
  | [] => 1
  | p :: ps => m p * weight (takeOne m p) ps

def total (m : Part → Nat) (ws : List (List Part)) : Nat :=
  (ws.map (weight m)).sum

theorem total_prepend (m : Part → Nat) (p : Part) (ws : List (List Part)) :
    total m (ws.map (p :: ·)) = m p * total (takeOne m p) ws := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, weight, Nat.mul_add, ih]

theorem total_flat (m : Part → Nat) (ps : List Part) (f : Part → List (List Part)) :
    total m (ps.flatMap f) = (ps.map (fun p => total m (f p))).sum := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    unfold total at *
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

section
variable {V : Type} [DecidableEq V]

/-- The abstract word computation counts the actual lists of vertices. -/
theorem abstract_count (label : V → Part) (R : Part → Part → Bool)
    (k : Nat) (vs : List V) (prev : Option V) (b : Caps)
    (hb : Within (stock label vs) b) :
    (paths (fun x y => R (label x) (label y)) k vs prev).length =
      total (stock label vs) (words R k b (prev.map label)) := by
  induction k generalizing vs prev b with
  | zero => simp [paths,words,total,weight]
  | succ k ih =>
    let f : Part → Nat := fun p =>
      if canFollow R (prev.map label) p then
        total (takeOne (stock label vs) p) (words R k (reduce b p) (some p))
      else 0
    rw [paths, List.length_flatMap, words, total_flat]
    refine Eq.trans (b := (vs.map (fun x => f (label x))).sum) ?_ ?_
    · apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      have step := reduce_valid hb (label x)
      rw [← stock_erase label hx] at step
      have h := ih (vs.erase x) (some x) (reduce b (label x)) step
      rw [stock_erase label hx] at h
      have e : canFollow (fun x y => R (label x) (label y)) prev x =
          canFollow R (prev.map label) (label x) := by cases prev <;> rfl
      simp only [f,e]
      split
      · rw [List.length_map]
        exact h
      · rfl
    · rw [group label vs f]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      by_cases hp : b p = some 0
      · have hz := Nat.eq_zero_of_le_zero (hb p 0 hp)
        simp [hz,hp,total]
      · simp only [hp,ite_false,f]
        split
        · exact (total_prepend _ _ _).symm
        · simp [total]
end

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem no_nine_words (pairModel clique : Bool) :
    words (edges pairModel clique) 9 (quotas pairModel) none = [] := by
  cases pairModel <;> cases clique <;> decide

def standardWords : List (List Part) := [
  [ordinary,core,ordinary,core,ordinary,core,centre,tip],
  [tip,centre,core,ordinary,core,ordinary,core,ordinary]]

def pairedWords : List (List Part) := [
  [ordinary,core,ordinary,core,ordinary,core,centre,tip],
  [ordinary,core,ordinary,core,ordinary,core,tip,centre],
  [ordinary,core,ordinary,core,centre,tip,core,ordinary],
  [ordinary,core,ordinary,core,tip,centre,core,ordinary],
  [ordinary,core,centre,tip,core,ordinary,core,ordinary],
  [ordinary,core,tip,centre,core,ordinary,core,ordinary],
  [centre,tip,core,ordinary,core,ordinary,core,ordinary],
  [tip,centre,core,ordinary,core,ordinary,core,ordinary]]

theorem eight_words (pairModel clique : Bool) :
    words (edges pairModel clique) 8 (quotas pairModel) none =
      if pairModel then pairedWords else standardWords := by
  cases pairModel <;> cases clique <;> decide


def quantities (a b : Nat) : Part → Nat
 | core => 3
 | centre => 1
 | ordinary => a
 | tip => b

theorem limits (pairModel : Bool) (a b : Nat) (hb : pairModel = true → b = 1) :
    Within (quantities a b) (quotas pairModel) := by
  intro p u hu
  cases pairModel <;> cases p <;> simp [quotas, quantities] at * <;> omega

theorem standard_total (a b : Nat) :
    total (quantities a b) standardWords = 12 * b * a * (a-1) * (a-2) := by
  simp [standardWords, total, weight, takeOne, quantities, Nat.sub_sub,
    Nat.mul_assoc]
  grind

theorem pair_total (a : Nat) :
    total (quantities a 1) pairedWords = 48 * a * (a-1) * (a-2) := by
  simp [pairedWords, total, weight, takeOne, quantities, Nat.sub_sub,
    Nat.mul_assoc]
  grind

section
variable {V : Type} [DecidableEq V]

def Fits (label : V → Part) (pairModel : Bool) (E : V → V → Bool) : Prop :=
  (∀ x y, edges pairModel false (label x) (label y) = true → E x y = true) ∧
  (∀ x y, E x y = true → edges pairModel true (label x) (label y) = true)

omit [DecidableEq V] in
theorem flatSub (vs : List V) (f g : V → List (List V))
    (h : ∀ x, (f x).Sublist (g x)) :
    (vs.flatMap f).Sublist (vs.flatMap g) := by
  induction vs with
  | nil => exact List.Sublist.refl _
  | cons x vs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h x).append ih

theorem paths_sub {E F : V → V → Bool} (h : ∀ x y, E x y = true → F x y = true)
    (k : Nat) (vs : List V) (prev : Option V) :
    (paths E k vs prev).Sublist (paths F k vs prev) := by
  induction k generalizing vs prev with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    rw [paths, paths]
    apply flatSub
    intro x
    have hc : canFollow E prev x = true → canFollow F prev x = true := by
      cases prev with
      | none => exact id
      | some y => exact h y x
    by_cases he : canFollow E prev x = true
    · simp only [he, hc he, ite_true]
      exact (ih _ _).map _
    · simp [he]

theorem paths_mono {E F : V → V → Bool} (h : ∀ x y, E x y = true → F x y = true)
    (k : Nat) (vs : List V) (prev : Option V) :
    (paths E k vs prev).length ≤ (paths F k vs prev).length :=
  (paths_sub h k vs prev).length_le

/-- Number of ordered eight-vertex paths and absence of nine-vertex paths,
for arbitrary optional edges between core vertices. -/
theorem construction_counts (label : V → Part) (vs : List V) (pairModel : Bool)
    (a b : Nat) (hb : pairModel = true → b = 1)
    (stock_ok : stock label vs = quantities a b)
    (E : V → V → Bool) (he : Fits label pairModel E) :
    (paths E 8 vs none).length =
      (if pairModel then 48 else 12 * b) * a * (a-1) * (a-2) ∧
    paths E 9 vs none = [] := by
  have within : Within (stock label vs) (quotas pairModel) := by
    rw [stock_ok]
    exact limits pairModel a b hb
  have full (edge : Bool) (k : Nat) :=
    abstract_count label (edges pairModel edge) k vs none _ within
  have eight (edge : Bool) :
      (paths (fun x y => edges pairModel edge (label x) (label y)) 8 vs none).length =
      (if pairModel then 48 else 12 * b) * a * (a-1) * (a-2) := by
    rw [full, Option.map_none, stock_ok, eight_words]
    cases pairModel with
    | false => exact standard_total a b
    | true =>
      rw [hb rfl]
      exact pair_total a
  constructor
  · have hi := paths_mono (E:=E) (F:=fun x y => edges pairModel true (label x) (label y))
      he.2 8 vs none
    have lo := paths_mono (E:=fun x y => edges pairModel false (label x) (label y)) (F:=E)
      he.1 8 vs none
    rw [eight] at hi lo
    exact Nat.le_antisymm hi lo
  · have h := paths_mono (E:=E) (F:=fun x y => edges pairModel true (label x) (label y))
      he.2 9 vs none
    rw [full, Option.map_none, no_nine_words] at h
    simpa [total] using h


def Chain (E : V → V → Bool) : Option V → List V → Prop
  | _, [] => True
  | prev, x::xs => canFollow E prev x = true ∧ Chain E (some x) xs

/-- The order and all simple-path constraints hold in both directions. -/
theorem mem_paths (E : V → V → Bool) (k : Nat) (vs : List V) (prev : Option V)
    (xs : List V) (hv : vs.Nodup) :
    xs ∈ paths E k vs prev ↔ xs.length = k ∧ xs.Nodup ∧
      (∀ y ∈ xs, y ∈ vs) ∧ Chain E prev xs := by
  induction k generalizing vs prev xs with
  | zero =>
    cases xs <;> simp [paths,Chain]
  | succ k ih =>
    rw [paths,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,h⟩
      split at h
      · rename_i he
        obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp h
        obtain ⟨hlen,hnd,hsub,hpath⟩ :=
          (ih (vs.erase x) (some x) ys (hv.erase x)).mp hy
        refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨?_,hnd⟩, ?_, he,hpath⟩
        · exact fun hz => hv.not_mem_erase (hsub x hz)
        · intro y hmem
          rcases List.mem_cons.mp hmem with heq | hm
          · exact heq.symm ▸ hx
          · exact List.mem_of_mem_erase (hsub y hm)
      · simp at h
    · rintro ⟨hlen,hnd,hsub,hchain⟩
      cases xs with
      | nil => simp at hlen
      | cons x ys =>
        rw [Chain] at hchain
        refine ⟨x, hsub _ (by simp), ?_⟩
        simp only [hchain.1, ite_true]
        apply List.mem_map.mpr
        refine ⟨ys, ?_, rfl⟩
        rw [List.nodup_cons] at hnd
        apply (ih (vs.erase x) (some x) ys (hv.erase x)).mpr
        refine ⟨by simpa using hlen,hnd.2,?_,hchain.2⟩
        intro y hy
        have hne : y ≠ x := fun he => hnd.1 (he ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy))

/-- The list of oriented paths contains no duplicates. -/
theorem distinct_paths (E : V → V → Bool) (k : Nat) (vs : List V) (prev : Option V)
    (hv : vs.Nodup) : (paths E k vs prev).Nodup := by
  induction k generalizing vs prev with
  | zero => simp [paths]
  | succ k ih =>
    rw [paths,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro x _
      split
      · rw [List.pairwise_map]
        apply List.Pairwise.imp _ (ih (vs.erase x) (some x) (hv.erase x))
        intro a b hab
        simp [hab]
      · simp
    · apply List.Pairwise.imp _ hv
      intro x y hxy a ha b hb
      split at ha
      case isFalse => simp at ha
      split at hb
      case isFalse => simp at hb
      obtain ⟨as',_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨bs',_,rfl⟩ := List.mem_map.mp hb
      simp [hxy]


omit [DecidableEq V] in
theorem choose_label {vs : List V} {p : Part} {label : V → Part}
    (h : 0 < stock label vs p) : ∃ x ∈ vs, label x = p :=
  List.mem_map.mp (List.count_pos_iff.mp h)

theorem two_more {vs : List V} {p : Part} {label : V → Part} {x : V}
    (hv : vs.Nodup) (hx : x ∈ vs) (he : label x = p) (h : 3 ≤ stock label vs p) :
    ∃ a b : V, a ∈ vs ∧ b ∈ vs ∧ label a = p ∧ label b = p ∧
      a ≠ b ∧ a ≠ x ∧ b ≠ x := by
  have c1 : 2 ≤ stock label (vs.erase x) p := by
    rw [stock_erase label hx, he]
    simp [takeOne]
    omega
  obtain ⟨b,hb,hb'⟩ := choose_label (Nat.lt_of_lt_of_le (by decide : 0 < 2) c1)
  have c2 : 0 < stock label ((vs.erase x).erase b) p := by
    rw [stock_erase label hb,hb']
    simp [takeOne]
    omega
  obtain ⟨a,ha,ha'⟩ := choose_label c2
  have hax := List.mem_of_mem_erase ha
  refine ⟨a,b,List.mem_of_mem_erase hax,List.mem_of_mem_erase hb,ha',hb',?_,?_,?_⟩
  · intro h'; subst a; exact (hv.erase x).not_mem_erase ha
  · intro h'; subst a; exact hv.not_mem_erase hax
  · intro h'; subst b; exact hv.not_mem_erase hb

/-- Attaining equality inside either completion forces all its nonoptional
edges. Choose any one vertex from each class. -/
theorem mandatory (vs : List V) (hv : vs.Nodup) (label : V → Part)
    (pairModel : Bool) (E : V → V → Bool)
    (hsub : ∀ x y, E x y = true → edges pairModel true (label x) (label y) = true)
    (hcnt : (paths E 8 vs none).length =
      (paths (fun x y => edges pairModel true (label x) (label y)) 8 vs none).length)
    (hcore : 3 ≤ stock label vs core) (hord : 3 ≤ stock label vs ordinary)
    (c w d t : V)
    (hc : c ∈ vs) (hw : w ∈ vs) (hd : d ∈ vs) (ht : t ∈ vs)
    (h₁ : label c = ordinary) (h₂ : label w = core)
    (h₃ : label d = centre) (h₄ : label t = tip) :
    E c w = true ∧ E w d = true ∧ E d t = true ∧ (pairModel = true → E w t = true) := by
  let G := fun x y => edges pairModel true (label x) (label y)
  have eq := (paths_sub (E:=E) (F:=G) hsub 8 vs none).eq_of_length hcnt
  obtain ⟨a,b,ha,hb,la,lb,hab,hac,hbc⟩ := two_more hv hc h₁ hord
  obtain ⟨u,v,hu,hv',lu,lv,huv,huw,hvw⟩ := two_more hv hw h₂ hcore
  have target : [a,u,b,v,c,w,d,t] ∈ paths E 8 vs none := by
    rw [eq, mem_paths _ _ _ _ _ hv]
    refine ⟨rfl,?_,?_,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
      grind (splits := 50) only
    · simp [ha,hb,hc,hu,hv',hw,hd,ht]
    · simp [Chain,canFollow,G,la,lb,lu,lv,h₁,h₂,h₃,h₄,edges]
  have ok := ((mem_paths _ _ _ _ _ hv).mp target).2.2.2
  simp only [Chain, canFollow, true_and, and_true] at ok
  refine ⟨ok.2.2.2.2.1,ok.2.2.2.2.2.1,ok.2.2.2.2.2.2,?_⟩
  intro hp
  have extra : [a,u,b,v,c,w,t,d] ∈ paths E 8 vs none := by
    rw [eq, mem_paths _ _ _ _ _ hv]
    refine ⟨rfl,?_,?_,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
      grind (splits := 50) only
    · simp [ha,hb,hc,hu,hv',hw,hd,ht]
    · simp [Chain,canFollow,G,la,lb,lu,lv,h₁,h₂,h₃,h₄,edges,hp]
  have more := ((mem_paths _ _ _ _ _ hv).mp extra).2.2.2
  simp only [Chain, canFollow, true_and, and_true] at more
  exact more.2.2.2.2.2.1

end

/-- An explicit finite vertex list with no identifications between classes. -/
def batch (p : Part) (n : Nat) := (List.range n).map (fun i => (p,i))

def vertices (a b : Nat) :=
  batch core 3 ++ batch ordinary a ++ batch centre 1 ++ batch tip b

theorem batch_nodup (p : Part) (n : Nat) : (batch p n).Nodup := by
  unfold batch
  rw [List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp _ List.nodup_range
  intro i j h
  simp [h]

theorem batch_mem {p : Part} {n : Nat} {v : Part × Nat} (h : v ∈ batch p n) :
    v.1 = p := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem vertices_distinct (a b : Nat) : (vertices a b).Nodup := by
  simp only [vertices,List.nodup_append,List.mem_append,batch_nodup]
  refine ⟨⟨⟨trivial,trivial,?_⟩,trivial,?_⟩,trivial,?_⟩
  · intro x hx y hy he
    subst y
    have := (batch_mem hx).symm.trans (batch_mem hy)
    contradiction
  · intro x hx y hy he
    subst y
    rcases hx with h|h <;> have := (batch_mem h).symm.trans (batch_mem hy) <;> contradiction
  · intro x hx y hy he
    subst y
    rcases hx with (h|h)|h <;> have := (batch_mem h).symm.trans (batch_mem hy) <;> contradiction

theorem vertices_length (a b : Nat) : (vertices a b).length = a+b+4 := by
  simp [vertices,batch]
  omega

theorem batch_stock (p q : Part) (n : Nat) :
    ((batch p n).map Prod.fst).count q = if p = q then n else 0 := by
  induction n with
  | zero => simp [batch]
  | succ n ih =>
    unfold batch at *
    rw [List.range_succ,List.map_append,List.map_append,List.count_append,ih]
    by_cases h : p = q <;> simp [h]

theorem vertices_stock (a b : Nat) : stock Prod.fst (vertices a b) = quantities a b := by
  funext p
  cases p <;> simp [vertices,stock,List.map_append,List.count_append,batch_stock,quantities]

def graph (paired : Bool) (x y : Part × Nat) : Bool :=
  x != y && edges paired true x.1 y.1

theorem no_loops (paired : Bool) (x : Part × Nat) : graph paired x x = false := by
  simp [graph]

theorem symmetric (paired : Bool) (x y : Part × Nat) :
    graph paired x y = graph paired y x := by
  unfold graph
  have h : (x != y) = (y != x) := by
    by_cases h : x = y
    · simp [h]
    · have h' := Ne.symm h
      rw [show (x != y) = true from bne_iff_ne.mpr h,
        show (y != x) = true from bne_iff_ne.mpr h']
  rw [h]
  cases hx : x.1 <;> cases hy : y.1 <;> rfl

theorem graph_fits (paired : Bool) : Fits Prod.fst paired (graph paired) := by
  constructor
  · intro x y he
    have ne : x ≠ y := by
      intro h; subst y
      cases h' : x.1 <;> simp [h',edges] at he
    rw [graph,Bool.and_eq_true]
    refine ⟨bne_iff_ne.mpr ne,?_⟩
    cases hx : x.1 <;> cases hy : y.1 <;> simp_all [edges]
  · intro x y he
    exact (Bool.and_eq_true _ _ ▸ he).2

theorem examples (paired : Bool) (a b : Nat) (hb : paired = true → b = 1) :
    let vs := vertices a b
    vs.Nodup ∧ vs.length = a+b+4 ∧
      (paths (graph paired) 8 vs none).Nodup ∧
      (paths (graph paired) 8 vs none).length =
        (if paired then 48 else 12 * b)*a*(a-1)*(a-2) ∧
      paths (graph paired) 9 vs none = [] := by
  exact ⟨vertices_distinct a b, vertices_length a b,
    distinct_paths _ _ _ _ (vertices_distinct a b),
    construction_counts _ _ _ _ _ hb (vertices_stock a b) _ (graph_fits paired)⟩

#print axioms construction_counts
#print axioms mem_paths
#print axioms distinct_paths
#print axioms mandatory
#print axioms no_loops
#print axioms symmetric
#print axioms examples
end PathModels
