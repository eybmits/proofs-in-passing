import Std

/-! Sliding independent sets. Edges are represented by a symmetric relation. -/
namespace Cactus
variable {V : Type} (E : V → V → Prop)
def Indep (I : V → Prop) : Prop := ∀ u v, I u → I v → ¬ E u v

def Step (I J : V → Prop) : Prop :=
  Indep E I ∧ Indep E J ∧ ∃ u v, E u v ∧ I u ∧ ¬ I v ∧ J v ∧ ¬ J u ∧
  ∀ x, x ≠ u → x ≠ v → (I x ↔ J x)

inductive Path (I : V → Prop) : (V → Prop) → Prop
| refl : Path I I
| next {J K} : Path I J → Step E J K → Path I K

def Support (I : V → Prop) (x : V) : Prop := ∃ J, Path E I J ∧ J x

theorem path_trans {I J K : V → Prop} (p : Path E I J) (q : Path E J K) :
    Path E I K := by
  induction q with
  | refl => exact p
  | next _ h ih => exact .next ih h

theorem path_symm (sym : ∀ x y, E x y → E y x) {I J : V → Prop}
    (p : Path E I J) : Path E J I := by
  induction p with
  | refl => exact .refl
  | next _ h ih =>
    obtain ⟨a,b,u,v,e,i,j,k,l,r⟩ := h
    exact path_trans E (.next .refl ⟨b,a,v,u,sym _ _ e,k,l,i,j,
       fun x xv xu => (r x xu xv).symm⟩) ih

theorem same_support (sym : ∀ x y, E x y → E y x) {I J : V → Prop}
    (p : Path E I J) : Support E I = Support E J := by
  funext x
  exact propext ⟨fun ⟨K,q,h⟩ => ⟨K,path_trans E (path_symm E sym p) q,h⟩,
                  fun ⟨K,q,h⟩ => ⟨K,path_trans E p q,h⟩⟩

#print axioms path_trans
#print axioms path_symm
#print axioms same_support
end Cactus

namespace Cactus
variable {V : Type} (E : V → V → Prop)

/-- Containment of a placement in a region. -/
def InRegion (S X : V → Prop) : Prop := ∀ v, X v → S v

/-- A walk using the subgraph induced by S. -/
inductive LocalPath (S I : V → Prop) : (V → Prop) → Prop
| refl : InRegion S I → LocalPath S I I
| next {J K} : LocalPath S I J → Step E J K → InRegion S K → LocalPath S I K

variable {S T I J : V → Prop} {v : V}

theorem inside (p : LocalPath E S I J) : InRegion S J := by
  cases p with
  | refl h => exact h
  | next _ _ h => exact h

theorem forget (p : LocalPath E S I J) : Path E I J := by
  induction p with
  | refl => exact .refl
  | next _ h _ ih => exact .next ih h

theorem enlarge (inc : InRegion T S) (p : LocalPath E S I J) :
    LocalPath E T I J := by
  induction p with
  | refl h => exact .refl (fun x hx => inc x (h x hx))
  | next _ e h ih => exact .next ih e (fun x hx => inc x (h x hx))

theorem remains_independent (h : Indep E I) (p : LocalPath E S I J) :
    Indep E J := by
  cases p with
  | refl _ => exact h
  | next _ e _ => exact e.2.1

def OneNeighbor (J : V → Prop) (v : V) : Prop :=
  ∃ u, J u ∧ E u v ∧ ∀ x, J x → E x v → x = u

/-- A single new vertex can be entered from the current induced subgraph. -/
def CanAdd (I S : V → Prop) (v : V) : Prop :=
  ¬S v ∧ ∃ J, LocalPath E S I J ∧ OneNeighbor E J v

def adjoin (S : V → Prop) (v : V) (x : V) : Prop := S x ∨ x = v

def FullInside (I S : V → Prop) : Prop :=
  ∀ x, S x → ∃ J, LocalPath E S I J ∧ J x

/-- Every departure from a region requires a unique occupied neighbor. -/
theorem departure {K : V → Prop} (p : LocalPath E S I J)
    (e : Step E J K) (hv : K v) (out : ¬S v) : CanAdd E I S v := by
  obtain ⟨_,ik,u,w,edge,ju,_,_,_,rest⟩ := e
  have nv : ¬J v := fun h => out (inside E p v h)
  have vu : v ≠ u := fun h => nv (h.symm ▸ ju)
  have vw : v = w := by
    apply Classical.byContradiction; intro h
    exact nv ((rest v vu h).mpr hv)
  subst w
  refine ⟨out,J,p,u,ju,edge,?_⟩
  intro x jx ex
  apply Classical.byContradiction; intro xu
  have xv : x ≠ v := fun h => nv (h ▸ jx)
  exact ik x v ((rest x xu xv).mp jx) hv ex

theorem perform_slide (sym : ∀ a b, E a b → E b a) (irr : ∀ x, ¬E x x)
    (ij : Indep E J) (nv : ¬J v) (w : OneNeighbor E J v) :
    ∃ K, Step E J K ∧ K v ∧ InRegion (adjoin J v) K := by
  obtain ⟨u,ju,e,uniq⟩ := w
  have uv : u ≠ v := fun h => nv (h ▸ ju)
  let K := fun x => (J x ∧ x ≠ u) ∨ x = v
  have ik : Indep E K := by
    intro x y hx hy
    rcases hx with ⟨jx,xu⟩|rfl <;> rcases hy with ⟨jy,yu⟩|rfl
    · exact ij x y jx jy
    · exact fun edge => xu (uniq x jx edge)
    · exact fun edge => yu (uniq y jy (sym _ _ edge))
    · exact irr _
  have kv : K v := .inr rfl
  have ku : ¬K u := by
    intro h
    rcases h with ⟨_,bad⟩|bad
    · exact bad rfl
    · exact uv bad
  refine ⟨K,⟨ij,ik,u,v,e,ju,nv,kv,ku,?_⟩,kv,?_⟩
  · intro x xu xv
    exact ⟨fun jx => .inl ⟨jx,xu⟩,
      fun h => h.elim (fun h => h.1) (fun h => False.elim (xv h))⟩
  · intro x hx
    exact hx.elim (fun h => .inl h.1) (fun h => .inr h)

theorem grow (sym : ∀ a b, E a b → E b a) (irr : ∀ x, ¬E x x)
    (hi : Indep E I) (full : FullInside E I S) (h : CanAdd E I S v) :
    FullInside E I (adjoin S v) := by
  have inc : InRegion (adjoin S v) S := fun _ hx => .inl hx
  intro x hx
  rcases hx with sx|rfl
  · obtain ⟨J,p,jx⟩ := full x sx
    exact ⟨J,enlarge E inc p,jx⟩
  obtain ⟨out,J,p,w⟩ := h
  have nv : ¬J x := fun jx => out (inside E p x jx)
  obtain ⟨K,e,kv,sub⟩ :=
    perform_slide E sym irr (remains_independent E hi p) nv w
  refine ⟨K,.next (enlarge E inc p) e ?_,kv⟩
  intro y ky
  exact (sub y ky).elim (fun jy => .inl (inside E p y jy)) (fun eq => .inr eq)

/-- Any order of additions may be used. -/
inductive Grown (I : V → Prop) : (V → Prop) → Prop
| init : Grown I I
| more {S : V → Prop} {v : V} : Grown I S → CanAdd E I S v → Grown I (adjoin S v)

theorem growth_invariant (sym : ∀ a b, E a b → E b a) (irr : ∀ x, ¬E x x)
    (hi : Indep E I) (g : Grown E I S) : InRegion S I ∧ FullInside E I S := by
  induction g with
  | init =>
    have sub : InRegion I I := fun _ h => h
    exact ⟨sub,fun x ix => ⟨I,.refl sub,ix⟩⟩
  | more _ h ih =>
    exact ⟨fun x ix => .inl (ih.1 x ix),grow E sym irr hi ih.2 h⟩

theorem closed (inc : InRegion S I) (stop : ∀ x, ¬CanAdd E I S x)
    (p : Path E I J) : LocalPath E S I J := by
  induction p with
  | refl => exact .refl inc
  | next _ e ih =>
    refine .next ih e ?_
    intro x hx
    apply Classical.byContradiction; intro bad
    exact stop x (departure E ih e hx bad)

theorem support_exact (sym : ∀ a b, E a b → E b a) (irr : ∀ x, ¬E x x)
    (hi : Indep E I) (g : Grown E I S) (stop : ∀ x, ¬CanAdd E I S x) :
    S = Support E I := by
  obtain ⟨sub,full⟩ := growth_invariant E sym irr hi g
  funext x
  apply propext
  constructor
  · intro sx
    obtain ⟨J,p,h⟩ := full x sx
    exact ⟨J,forget E p,h⟩
  · rintro ⟨J,p,h⟩
    exact inside E (closed E sub stop p) x h

#print axioms inside
#print axioms forget
#print axioms enlarge
#print axioms remains_independent
#print axioms departure
#print axioms perform_slide
#print axioms grow
#print axioms growth_invariant
#print axioms closed
#print axioms support_exact
end Cactus
/-!
Replay between consecutive exterior crossings.

The following state model separates the branch H from the exterior R and
their common port p. P.Matched means a position is paired with vacancies.
P.Clear means no boundary vertex in H is occupied. Quantities A and F are
the two invariants of the replacement. All requirements on a branch are
explicit in Profile below. Its assumptions are proved for the two concrete
trees in the accompanying argument, outside this file.
-/
namespace Cactus.Replay

inductive Walk {X : Type} (e : X → X → Prop) (x : X) : X → Prop
| refl : Walk e x x
| next {y z} : Walk e x y → e y z → Walk e x z

namespace Walk
variable {X : Type} {e : X → X → Prop} {x y z : X}

theorem trans (p : Walk e x y) (q : Walk e y z) : Walk e x z := by
  induction q with
  | refl => exact p
  | next _ a ih => exact .next ih a

theorem reverse (h : ∀ a b, e a b → e b a) (p : Walk e x y) : Walk e y x := by
  induction p with
  | refl => exact .refl
  | next _ a ih => exact trans (.next .refl (h _ _ a)) ih

#print axioms trans
#print axioms reverse
end Walk

structure Branch where
  State : Type
  count : State → Nat
  Clear : State → Prop
  Matched : State → Prop
  slide : State → State → Prop
  insert : State → State → Prop
  sym : ∀ a b, slide a b → slide b a
  size : ∀ a b, slide a b → count a = count b
  inc : ∀ a b, insert a b → count b = count a + 1
  preserve : ∀ a b, slide a b → Matched a → Matched b

def Ready (P : Branch) (b : P.State) : Prop := P.Clear b ∧ P.Matched b

structure Profile (P : Branch) (A : Nat) (F : Prop) : Prop where
  bound : ∀ b, Ready P b → P.count b ≤ A
  supply : ∀ j, j ≤ A → ∃ b, Ready P b ∧ P.count b = j
  top : F ↔ ∃ b c, Ready P b ∧ P.count b = A ∧ P.insert b c
  -- A positive matched state can reach some boundary vertex.
  contact : ∀ b, P.Matched b → 0 < P.count b →
    ∃ c, Walk P.slide b c ∧ ¬ P.Clear c
  -- The first occupation of the boundary introduces exactly one token.
  -- Removing that token gives a clear matched state.
  remove : ∀ b c, Ready P b → P.slide b c → ¬P.Clear c →
    ∃ d, Ready P d ∧ P.insert d c

variable {P Q : Branch} {A : Nat} {F : Prop}

/-- A transition from a clear state to the first nonclear state. -/
theorem first_contact (h : Profile P A F) {b c : P.State}
    (b0 : Ready P b) (p : Walk P.slide b c) (nc : ¬P.Clear c) :
    ∃ d e, Ready P d ∧ P.insert d e ∧ Walk P.slide b e ∧ P.count e = P.count b := by
  have inv : ∀ t, Walk P.slide b t → P.Matched t ∧ P.count t = P.count b := by
    intro t r
    induction r with
    | refl => exact ⟨b0.2,rfl⟩
    | next _ s ih => exact ⟨P.preserve _ _ s ih.1, (P.size _ _ s).symm.trans ih.2⟩
  induction p with
  | refl => exact False.elim (nc b0.1)
  | @next x y r s ih =>
    by_cases clear : P.Clear x
    · obtain ⟨d,hd,i⟩ := h.remove x y ⟨clear,(inv x r).1⟩ s nc
      exact ⟨d,y,hd,i,.next r s,(inv y (.next r s)).2⟩
    · exact ih clear

/-- At every n below the top, insert and then reach a clear state at n+1. -/
theorem rise (h : Profile P A F) {n : Nat} (lt : n < A) :
    ∃ d e b, Ready P d ∧ P.count d = n ∧ P.insert d e ∧
      Walk P.slide b e ∧ Ready P b ∧ P.count b = n + 1 := by
  obtain ⟨b,hb,nb⟩ := h.supply (n+1) lt
  obtain ⟨c,r,nc⟩ := h.contact b hb.2 (by omega)
  obtain ⟨d,e,hd,i,w,ne⟩ := first_contact h hb r nc
  have ie := P.inc d e i
  exact ⟨d,e,b,hd,by omega,i,w,hb,nb⟩

theorem can_park (h : Profile P A F) {n : Nat} (le : n ≤ A) (ok : n < A ∨ F) :
    ∃ d e, Ready P d ∧ P.count d = n ∧ P.insert d e := by
  by_cases lt : n < A
  · obtain ⟨d,e,_,hd,nd,i,_⟩ := rise h lt
    exact ⟨d,e,hd,nd,i⟩
  · have eq : n = A := by omega
    rw [eq]
    exact h.top.mp (ok.resolve_left lt)

structure Exterior where
  State : Type
  Free : State → Prop
  slide : State → State → Prop
  sym : ∀ x y, slide x y → slide y x

/-- A position records p, the branch state and the exterior state. -/
structure Pos (P : Branch) (R : Exterior) where
  onPort : Bool
  branch : P.State
  outside : R.State

variable {R : Exterior}

/-- Status adjacent to an exterior crossing. -/
def Endpoint (s : Pos P R) : Prop :=
  Ready P s.branch ∧ (s.onPort = true → R.Free s.outside)

def Weight (s : Pos P R) : Nat := P.count s.branch + s.onPort.toNat

/-- Moves which do not cross from p to the exterior or back. -/
inductive Link (P : Branch) (R : Exterior) : Pos P R → Pos P R → Prop
| outer {x y t b} : R.slide x y → (t = true → R.Free x ∧ R.Free y) →
    Link P R ⟨t,b,x⟩ ⟨t,b,y⟩
| inner {b c t x} : P.slide b c → (t = true → P.Clear b ∧ P.Clear c ∧ R.Free x) →
    Link P R ⟨t,b,x⟩ ⟨t,c,x⟩
| park {b c x} : P.insert b c → P.Clear b → R.Free x →
    Link P R ⟨true,b,x⟩ ⟨false,c,x⟩
| take {b c x} : P.insert b c → P.Clear b → R.Free x →
    Link P R ⟨false,c,x⟩ ⟨true,b,x⟩

variable {s t u : Pos P R}

theorem link_sym (s t : Pos P R) (l : Link P R s t) : Link P R t s := by
  cases l with
  | outer m h => exact .outer (R.sym _ _ m) (fun e => ⟨(h e).2,(h e).1⟩)
  | inner m h => exact .inner (P.sym _ _ m) (fun e => ⟨(h e).2.1,(h e).1,(h e).2.2⟩)
  | park m a b => exact .take m a b
  | take m a b => exact .park m a b

theorem link_weight (l : Link P R s t) : Weight s = Weight t := by
  cases l with
  | outer => rfl
  | inner m _ => exact congrArg (· + _) (P.size _ _ m)
  | park m _ _ => exact (P.inc _ _ m).symm
  | take m _ _ => exact P.inc _ _ m

theorem weight (w : Walk (Link P R) s t) : Weight s = Weight t := by
  induction w with
  | refl => rfl
  | next _ m ih => exact ih.trans (link_weight m)

theorem project (w : Walk (Link P R) s t) : Walk R.slide s.outside t.outside := by
  induction w with
  | refl => exact .refl
  | next _ m ih =>
    cases m with
    | outer e _ => exact .next ih e
    | inner | park | take => exact ih

theorem walk_off {x y : R.State} (b : P.State) (w : Walk R.slide x y) :
    Walk (Link P R) ⟨false,b,x⟩ ⟨false,b,y⟩ := by
  induction w with
  | refl => exact .refl
  | next _ m ih => exact .next ih (.outer m (by simp))

theorem inside_off {b c : P.State} (x : R.State) (w : Walk P.slide b c) :
    Walk (Link P R) ⟨false,b,x⟩ ⟨false,c,x⟩ := by
  induction w with
  | refl => exact .refl
  | next _ m ih => exact .next ih (.inner m (by simp))

/-- The exception to replay with the port off. If F is false at the
top level and the port starts on, it stays on throughout the gap. -/
theorem locked (h : Profile P A F) (hs : Endpoint s) (on : s.onPort = true)
    (top : P.count s.branch = A) (no : ¬F)
    (b : Q.State) (w : Walk (Link P R) s t) :
    t.onPort = true ∧ Endpoint t ∧ P.count t.branch = A ∧
    Walk (Link Q R) ⟨true,b,s.outside⟩ ⟨true,b,t.outside⟩ := by
  induction w with
  | refl => exact ⟨on,hs,top,.refl⟩
  | next _ m ih =>
    obtain ⟨on',ok,n,w'⟩ := ih
    cases m with
    | outer e y =>
      exact ⟨on',⟨ok.1,fun _ => (y on').2⟩,n,.next w' (.outer e (fun _ => y on'))⟩
    | inner e y =>
      exact ⟨on',⟨⟨(y on').2.1,P.preserve _ _ e ok.1.2⟩,ok.2⟩,
        (P.size _ _ e).symm.trans n,w'⟩
    | park e _ _ =>
      exact False.elim (no (h.top.mpr ⟨_,_,ok.1,n,e⟩))
    | take => contradiction

def Fits (s : Pos P R) (a : Pos Q R) : Prop :=
  Endpoint a ∧ a.onPort = s.onPort ∧ a.outside = s.outside ∧ Q.count a.branch = P.count s.branch

/-- Both endpoint records can be joined to a common internal state with
the port vacant, keeping their respective exterior states fixed. -/
def Hub (Q : Branch) (s t : Pos P R) : Prop :=
  ∃ (a b : Pos Q R) (z : Q.State), Fits s a ∧ Fits t b ∧
    Walk (Link Q R) a ⟨false,z,s.outside⟩ ∧ Walk (Link Q R) b ⟨false,z,t.outside⟩

theorem hub_or_locked (h : Profile P A F) (g : Profile Q A F)
    (hs : Endpoint s) (ht : Endpoint t) (conserve : Weight s = Weight t) :
    Hub Q s t ∨ (s.onPort = true ∧ P.count s.branch = A ∧ ¬F) := by
  obtain ⟨p,i,x⟩ := s
  obtain ⟨q,j,y⟩ := t
  have bi : P.count i ≤ A := h.bound _ hs.1
  have bj : P.count j ≤ A := h.bound _ ht.1
  cases p <;> cases q <;> simp only [Weight,Bool.toNat_false,Bool.toNat_true] at conserve
  · obtain ⟨b,hb,nb⟩ := g.supply _ bi
    exact .inl ⟨⟨false,b,x⟩,⟨false,b,y⟩,b,
      ⟨⟨hb,by simp⟩,rfl,rfl,nb⟩,⟨⟨hb,by simp⟩,rfl,rfl,by dsimp; omega⟩,.refl,.refl⟩
  · obtain ⟨d,e,b,hd,nd,ins,w,hb,nb⟩ := rise g (show P.count j < A by omega)
    exact .inl ⟨⟨false,b,x⟩,⟨true,d,y⟩,e,
      ⟨⟨hb,by simp⟩,rfl,rfl,by dsimp; omega⟩,⟨⟨hd,ht.2⟩,rfl,rfl,nd⟩,
      inside_off x w,.next .refl (.park ins hd.1 (ht.2 rfl))⟩
  · obtain ⟨d,e,b,hd,nd,ins,w,hb,nb⟩ := rise g (show P.count i < A by omega)
    exact .inl ⟨⟨true,d,x⟩,⟨false,b,y⟩,e,
      ⟨⟨hd,hs.2⟩,rfl,rfl,nd⟩,⟨⟨hb,by simp⟩,rfl,rfl,by dsimp; omega⟩,
      .next .refl (.park ins hd.1 (hs.2 rfl)),inside_off y w⟩
  · by_cases ok : P.count i < A ∨ F
    · obtain ⟨d,e,hd,nd,ins⟩ := can_park g bi ok
      exact .inl ⟨⟨true,d,x⟩,⟨true,d,y⟩,e,
        ⟨⟨hd,hs.2⟩,rfl,rfl,nd⟩,⟨⟨hd,ht.2⟩,rfl,rfl,by dsimp; omega⟩,
        .next .refl (.park ins hd.1 (hs.2 rfl)),.next .refl (.park ins hd.1 (ht.2 rfl))⟩
    · have ge : ¬P.count i < A := fun lt => ok (.inl lt)
      exact .inr ⟨rfl,show P.count i = A by omega,fun f => ok (.inr f)⟩

/-- Replay an arbitrary gap in any branch with the same profile.
Both crossing endpoints agree on port status, exterior and internal count.
The chosen intermediate observation of the exterior is retained, and
vacancy of the port at that observation is retained as well. -/
theorem gap_replay (h : Profile P A F) (g : Profile Q A F)
    (hs : Endpoint s) (ht : Endpoint t)
    (w : Walk (Link P R) s u) (v : Walk (Link P R) u t) :
    ∃ a b c : Pos Q R, Fits s a ∧ Fits t b ∧ c.outside = u.outside ∧
      (u.onPort = false → c.onPort = false) ∧
      Walk (Link Q R) a c ∧ Walk (Link Q R) c b := by
  rcases hub_or_locked h g hs ht (weight (w.trans v)) with openCase|⟨on,top,no⟩
  · obtain ⟨a,b,z,fa,fb,wa,wb⟩ := openCase
    exact ⟨a,b,⟨false,z,u.outside⟩,fa,fb,rfl,fun _ => rfl,
      wa.trans (walk_off z (project w)), (walk_off z (project v)).trans (wb.reverse link_sym)⟩
  · obtain ⟨b,hb,nb⟩ := g.supply A (Nat.le_refl A)
    obtain ⟨ou,hu,nu,w'⟩ := locked h hs on top no b w
    obtain ⟨ot,_,nt,v'⟩ := locked h hu ou nu no b v
    exact ⟨⟨true,b,s.outside⟩,⟨true,b,t.outside⟩,⟨true,b,u.outside⟩,
      ⟨⟨hb,fun _ => hs.2 on⟩,on.symm,rfl,nb.trans top.symm⟩,
      ⟨⟨hb,fun _ => ht.2 ot⟩,ot.symm,rfl,nb.trans nt.symm⟩,
      rfl,by simp [ou],w',v'⟩

#print axioms first_contact
#print axioms rise
#print axioms can_park
#print axioms link_sym
#print axioms link_weight
#print axioms weight
#print axioms project
#print axioms walk_off
#print axioms inside_off
#print axioms locked
#print axioms hub_or_locked
#print axioms gap_replay
end Cactus.Replay

namespace Cactus.Replay

variable {P Q : Branch} {R : Exterior} {A : Nat} {F : Prop}
variable {s t u : Pos P R} {a b : Pos Q R}

/-- E is the exterior part of a crossing from the on side to the off side.
In this model only crossings with matched representatives are admitted.
The obstruction lemma gives that restriction in a full class. -/
def Cross (E : R.State → R.State → Prop) (s t : Pos P R) : Prop :=
  Endpoint s ∧ Endpoint t ∧ s.branch = t.branch ∧
  ((s.onPort = true ∧ t.onPort = false ∧ E s.outside t.outside) ∨
   (s.onPort = false ∧ t.onPort = true ∧ E t.outside s.outside))

def Move (E : R.State → R.State → Prop) (s t : Pos P R) : Prop :=
  Link P R s t ∨ Cross E s t

def Anchor (E : R.State → R.State → Prop) (s : Pos P R) : Prop :=
  ∃ t, Cross E s t

def Segment (E : R.State → R.State → Prop) (s t : Pos P R) : Prop :=
  Anchor E s ∧ Anchor E t ∧ (Cross E s t ∨ Walk (Link P R) s t)

def Connected (Q : Branch) : Prop :=
  ∀ x y, Ready Q x → Ready Q y → Q.count x = Q.count y → Walk Q.slide x y

variable {E : R.State → R.State → Prop}

theorem cross_sym (m : Cross E s t) : Cross E t s := by
  obtain ⟨hs,ht,c,⟨x,y,e⟩|⟨x,y,e⟩⟩ := m
  · exact ⟨ht,hs,c.symm,.inr ⟨y,x,e⟩⟩
  · exact ⟨ht,hs,c.symm,.inl ⟨y,x,e⟩⟩

theorem move_sym (s t : Pos P R) (m : Move E s t) : Move E t s :=
  m.elim (fun l => .inl (link_sym s t l)) (fun e => .inr (cross_sym e))

theorem anchor_ready (h : Anchor E s) : Endpoint s := by
  obtain ⟨_,m⟩ := h
  exact m.1

theorem promote (E : R.State → R.State → Prop) (w : Walk (Link P R) s t) :
    Walk (Move E) s t := by
  induction w with
  | refl => exact .refl
  | next _ l ih => exact .next ih (.inl l)

/-- With fixed branch data the same exterior crossing is available. -/
theorem lift_cross (m : Cross E s t) (f : Fits s a) :
    ∃ b : Pos Q R, Cross E a b ∧ Fits t b := by
  obtain ⟨_,ht,c,h⟩ := m
  obtain ⟨ea,o,v,n⟩ := f
  let b : Pos Q R := ⟨t.onPort,a.branch,t.outside⟩
  have eb : Endpoint b := ⟨ea.1,ht.2⟩
  refine ⟨b,⟨ea,eb,rfl,?_⟩,eb,rfl,rfl,n.trans (congrArg P.count c)⟩
  simpa only [b,o,v] using h

/-- Two representatives of the same crossing side can be joined.
If the port is occupied, cross, adjust on the off side and cross back. -/
theorem align (conn : Connected Q) (h : Anchor E s) (fa : Fits s a) (fb : Fits s b) :
    Walk (Move E) a b := by
  obtain ⟨t,m⟩ := h
  have branchWalk := conn _ _ fa.1.1 fb.1.1 (fa.2.2.2.trans fb.2.2.2.symm)
  have off : ∀ {i j : Pos Q R}, Fits s i → Fits s j →
      s.onPort = false → Walk (Move E) i j := by
    rintro ⟨x,d,r⟩ ⟨y,e,z⟩ ⟨hi,xi,ri,ni⟩ ⟨hj,yj,zj,nj⟩ os
    change x = _ at xi
    change y = _ at yj
    change r = _ at ri
    change z = _ at zj
    have w := conn d e hi.1 hj.1 (ni.trans nj.symm)
    rw [xi,yj,os,ri,zj]
    exact promote E (inside_off _ w)
  rcases m.2.2.2 with ⟨_,ot,_⟩|⟨os,_,_⟩
  · obtain ⟨⟨x,d,r⟩,la,_,xd,rd,_⟩ := lift_cross m fa
    obtain ⟨⟨y,e,z⟩,lb,_,ye,ze,_⟩ := lift_cross m fb
    have w : Walk (Move E) ⟨x,d,r⟩ ⟨y,e,z⟩ := by
      change x = _ at xd
      change y = _ at ye
      change r = _ at rd
      change z = _ at ze
      rw [xd,ye,ot,rd,ze]
      have ad : a.branch = d := la.2.2.1
      have be : b.branch = e := lb.2.2.1
      rw [ad,be] at branchWalk
      exact promote E (inside_off _ branchWalk)
    exact .next (Walk.trans (.next .refl (.inr la)) w) (.inr (cross_sym lb))
  · exact off fa fb os

theorem representative (h : Profile P A F) (g : Profile Q A F) (hs : Endpoint s) :
    ∃ a : Pos Q R, Fits s a := by
  obtain ⟨d,r,n⟩ := g.supply _ (h.bound _ hs.1)
  exact ⟨⟨s.onPort,d,s.outside⟩,⟨r,hs.2⟩,rfl,rfl,n⟩

theorem split_walk (hs : Anchor E s) (w : Walk (Move E) s u) :
    ∃ t, Anchor E t ∧ Walk (Segment E) s t ∧ Walk (Link P R) t u := by
  induction w with
  | refl => exact ⟨_,hs,.refl,.refl⟩
  | @next x y _ m ih =>
    obtain ⟨d,hd,pre,tail⟩ := ih
    rcases m with l|c
    · exact ⟨d,hd,pre,.next tail l⟩
    · have hx : Anchor E x := ⟨y,c⟩
      have hy : Anchor E y := ⟨x,cross_sym c⟩
      exact ⟨y,hy,.next (.next pre ⟨hd,hx,.inr tail⟩) ⟨hx,hy,.inl c⟩,.refl⟩

theorem segment_replay (h : Profile P A F) (g : Profile Q A F)
    (conn : Connected Q) (w : Segment E s t) (fa : Fits s a) (fb : Fits t b) :
    Walk (Move E) a b := by
  obtain ⟨hs,ht,c|l⟩ := w
  · obtain ⟨z,m,fz⟩ := lift_cross c fa
    exact Walk.trans (.next .refl (.inr m)) (align conn ht fz fb)
  · obtain ⟨x,y,z,fx,fy,_,_,l₁,l₂⟩ :=
      gap_replay h g (anchor_ready hs) (anchor_ready ht) l .refl
    exact ((align conn hs fa fx).trans (promote E (l₁.trans l₂))).trans
      (align conn ht fy fb)

theorem segments_replay (h : Profile P A F) (g : Profile Q A F)
    (conn : Connected Q) (hs : Anchor E s)
    (w : Walk (Segment E) s t) (fa : Fits s a) (fb : Fits t b) :
    Walk (Move E) a b := by
  induction w generalizing b with
  | refl => exact align conn hs fa fb
  | next _ seg ih =>
    obtain ⟨z,fz⟩ := representative h g (anchor_ready seg.1)
    exact (ih fz).trans (segment_replay h g conn seg fz fb)

/-- Replay between specified representatives, keeping a chosen exterior
observation. This includes excursions from a crossing and back. -/
theorem crossing_replay (h : Profile P A F) (g : Profile Q A F)
    (conn : Connected Q) (hs : Anchor E s) (ht : Anchor E t)
    (w : Walk (Move E) s u) (v : Walk (Move E) u t)
    (fa : Fits s a) (fb : Fits t b) :
    ∃ c : Pos Q R, c.outside = u.outside ∧ (u.onPort = false → c.onPort = false) ∧
      Walk (Move E) a c ∧ Walk (Move E) c b := by
  obtain ⟨d,hd,sd,du⟩ := split_walk hs w
  obtain ⟨e,he,te,eu⟩ := split_walk ht (v.reverse move_sym)
  obtain ⟨x,y,z,fx,fy,r,o,p,q⟩ := gap_replay h g
    (anchor_ready hd) (anchor_ready he) du (eu.reverse link_sym)
  exact ⟨z,r,o,
    (segments_replay h g conn hs sd fa fx).trans (promote E p),
    (promote E q).trans ((segments_replay h g conn ht te fb fy).reverse move_sym)⟩

#print axioms cross_sym
#print axioms move_sym
#print axioms anchor_ready
#print axioms promote
#print axioms lift_cross
#print axioms align
#print axioms representative
#print axioms split_walk
#print axioms segment_replay
#print axioms segments_replay
#print axioms crossing_replay
end Cactus.Replay
/-! Product decomposition for classes without exterior crossings. -/
namespace Cactus.Replay

variable {P : Branch} {R : Exterior} {A : Nat} {F : Prop}
variable {s t : Pos P R}

def emptyExterior : Exterior where
  State := Unit
  Free := fun _ => True
  slide := fun _ _ => False
  sym := fun _ _ h => h

abbrev Inner (P : Branch) := Pos P emptyExterior
abbrev Internal (P : Branch) := Link P emptyExterior

def restrict (s : Pos P R) : Inner P := ⟨s.onPort, s.branch, ()⟩
def pair (q : Inner P) (r : R.State) : Pos P R := ⟨q.onPort, q.branch, r⟩

theorem project_inner (w : Walk (Link P R) s t) :
    Walk (Internal P) (restrict s) (restrict t) := by
  induction w with
  | refl => exact .refl
  | next _ m ih =>
    cases m with
    | outer => exact ih
    | inner e h =>
      exact .next ih (.inner e (fun b => ⟨(h b).1,(h b).2.1,True.intro⟩))
    | park e h _ => exact .next ih (.park e h True.intro)
    | take e h _ => exact .next ih (.take e h True.intro)

theorem lift_inner {q q' : Inner P} (w : Walk (Internal P) q q')
    {r : R.State} (hr : R.Free r) :
    Walk (Link P R) (pair q r) (pair q' r) := by
  induction w with
  | refl => exact .refl
  | next _ m ih =>
    cases m with
    | outer e _ => exact False.elim e
    | inner e h =>
      exact .next ih (.inner e (fun b => ⟨(h b).1,(h b).2.1,hr⟩))
    | park e h _ => exact .next ih (.park e h hr)
    | take e h _ => exact .next ih (.take e h hr)

theorem lift_outer {x y : R.State} (w : Walk R.slide x y)
    {q : Inner P} (off : q.onPort = false) :
    Walk (Link P R) (pair q x) (pair q y) := by
  unfold pair
  rw [off]
  exact walk_off q.branch w

/-- Starting with the port occupied and the exterior clear, independent
movements suffice to reach every compatible pair of projected states,
provided some port vacancy can be attained. -/
theorem join_pair (free : R.Free s.outside)
    {q off : Inner P} {r : R.State} (openWalk : Walk (Internal P) (restrict s) off)
    (openPort : off.onPort = false) (inner : Walk (Internal P) (restrict s) q)
    (outer : Walk R.slide s.outside r) (ok : q.onPort = true → R.Free r) :
    Walk (Link P R) s (pair q r) := by
  by_cases h : q.onPort = true
  · have a : Walk (Link P R) s (pair off s.outside) := lift_inner openWalk free
    have b : Walk (Link P R) (pair off s.outside) (pair off r) := lift_outer outer openPort
    have c := lift_inner ((openWalk.reverse link_sym).trans inner) (ok h)
    exact (a.trans b).trans c
  · have h' : q.onPort = false := Bool.eq_false_iff.mpr h
    have a : Walk (Link P R) s (pair q s.outside) := lift_inner inner free
    exact a.trans (lift_outer outer h')

/-- Exact product characterization under the compatibility condition. -/
theorem product (free : R.Free s.outside) {off : Inner P}
    (openWalk : Walk (Internal P) (restrict s) off) (openPort : off.onPort = false)
    (ok : t.onPort = true → R.Free t.outside) :
    Walk (Link P R) s t ↔
      Walk (Internal P) (restrict s) (restrict t) ∧ Walk R.slide s.outside t.outside := by
  constructor
  · exact fun w => ⟨project_inner w,project w⟩
  · intro h
    exact join_pair free openWalk openPort h.1 h.2 ok

/-- The arithmetic conclusion in the non-crossing case.
The smaller-graph induction in the paper supplies the 'small' premise.
The exterior sends a token when it can first reach a port neighbor. -/
theorem no_crossing_top (h : Profile P A F) (hs : Endpoint s)
    (on : s.onPort = true) (off : t.onPort = false) (w : Walk (Link P R) s t)
    (send : R.State → Prop)
    (arrival : ∃ r, Walk R.slide s.outside r ∧ send r)
    (none : ∀ u, Walk (Link P R) s u → u.onPort = false →
                P.Clear u.branch → ¬send u.outside)
    (small : Weight s ≤ A → ∃ q, Walk (Internal P) (restrict s) q ∧
                  q.onPort = false ∧ P.Clear q.branch) :
    Weight s = A+1 ∧ F := by
  have exceeds : ¬Weight s ≤ A := by
    intro le
    obtain ⟨q,p,oq,cq⟩ := small le
    obtain ⟨r,z,ready⟩ := arrival
    have a : Walk (Link P R) s (pair q s.outside) := lift_inner p (hs.2 on)
    have b : Walk (Link P R) (pair q s.outside) (pair q r) := lift_outer z oq
    exact none _ (a.trans b) oq cq ready
  have upper := h.bound _ hs.1
  have eq : Weight s = P.count s.branch + 1 := by simp [Weight,on]
  have max : P.count s.branch = A := by omega
  refine ⟨by omega,?_⟩
  apply Classical.byContradiction
  intro no
  have contradictionOn := (locked (Q := P) h hs on max no s.branch w).1
  simp [off] at contradictionOn

#print axioms project_inner
#print axioms lift_inner
#print axioms lift_outer
#print axioms join_pair
#print axioms product
#print axioms no_crossing_top
end Cactus.Replay
/-! An instantiation by actual graph placements and matched tokens.
The graph lemmas required here are stated as ordinary hypotheses, not
assumptions of a new logical system. The accompanying proof of the tree
lemma supplies connectivity and full support of matched states in a tree. -/
namespace Cactus.Concrete
open Cactus.Replay
open Classical

variable {V : Type}

/-- A finite undirected graph with a designated boundary. -/
structure Side (V : Type) where
  E : V → V → Prop
  sym : ∀ u v, E u v → E v u
  irr : ∀ x, ¬ E x x
  vertices : List V
  complete : ∀ x, x ∈ vertices
  once : vertices.Nodup
  boundary : V → Prop
  nonempty : ∃ x, boundary x

noncomputable def tally (X : V → Prop) : List V → Nat
  | [] => 0
  | a :: xs => (if X a then 1 else 0) + tally X xs

theorem tally_congr {X Y : V → Prop} {L : List V}
    (h : ∀ x, x ∈ L → (X x ↔ Y x)) : tally X L = tally Y L := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    rw [tally,tally,h a (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem tally_add {X : V → Prop} {v : V} {L : List V}
    (nd : L.Nodup) (found : v ∈ L) (absent : ¬ X v) :
    tally (adjoin X v) L = tally X L + 1 := by
  induction L with
  | nil => simp at found
  | cons a xs ih =>
    obtain ⟨avoid,distinct⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp found with rfl|inside
    · have eq : tally (adjoin X v) xs = tally X xs := by
        apply tally_congr
        intro x hx
        have ne : x ≠ v := fun h => avoid (h ▸ hx)
        simp [adjoin,ne]
      have present : adjoin X v v := .inr rfl
      rw [tally,tally,eq,ite_eq_left present,ite_eq_right absent]
      omega
    · have ne : a ≠ v := fun h => avoid (h.symm ▸ inside)
      have eq : adjoin X v a ↔ X a := by simp [adjoin,ne]
      rw [tally,tally,eq,ih distinct inside]
      omega

theorem tally_pos {X : V → Prop} {L : List V} (h : 0 < tally X L) :
    ∃ x, X x := by
  induction L with
  | nil => simp [tally] at h
  | cons a xs ih =>
    by_cases ha : X a
    · exact ⟨a,ha⟩
    · apply ih
      simpa [tally,ha] using h

variable (H : Side V)
abbrev Placement (H : Side V) := {X : V → Prop // Indep H.E X}

noncomputable def count (X : V → Prop) : Nat := tally X H.vertices

/-- Only the values of the matching function on tokens matter. -/
def Paired (X : V → Prop) : Prop :=
  ∃ f : V → V, (∀ x, X x → H.E x (f x)) ∧
               (∀ x y, X x → X y → f x = f y → x = y)

def Clear (X : V → Prop) : Prop := ∀ x, X x → ¬H.boundary x

def Put (X Y : V → Prop) : Prop :=
  ∃ b, H.boundary b ∧ ¬ X b ∧ Y = adjoin X b

variable {X Y : V → Prop}

theorem insert_count (i : Put H X Y) : count H Y = count H X + 1 := by
  obtain ⟨b,_,h,rfl⟩ := i
  exact tally_add H.once (H.complete _) h

theorem split_step (m : Step H.E X Y) :
    ∃ D u v, H.E u v ∧ ¬D u ∧ ¬D v ∧ X = adjoin D u ∧ Y = adjoin D v := by
  obtain ⟨_,_,u,v,e,xu,nx,yv,ny,rest⟩ := m
  let D := fun x => X x ∧ x ≠ u
  refine ⟨D,u,v,e,fun h => h.2 rfl,fun h => nx h.1,?_,?_⟩
  · funext x
    by_cases h : x = u
    · subst x
      simp [adjoin,xu]
    · simp [adjoin,D,h]
  · funext x
    by_cases h : x = v
    · subst x
      simp [adjoin,yv]
    · by_cases g : x = u
      · subst x
        simp [adjoin,D,h,ny]
      · simp [adjoin,D,g,h,rest x g h]

theorem slide_count (m : Step H.E X Y) : count H X = count H Y := by
  obtain ⟨D,u,v,_,nu,nv,rfl,rfl⟩ := split_step H m
  exact (tally_add H.once (H.complete u) nu).trans
    (tally_add H.once (H.complete v) nv).symm

theorem paired_subset (h : Paired H X) (sub : InRegion X Y) : Paired H Y := by
  obtain ⟨f,w,i⟩ := h
  exact ⟨f,fun x yx => w x (sub x yx),
         fun x y yx yy => i x y (sub x yx) (sub y yy)⟩

theorem paired_slide (m : Step H.E X Y) (h : Paired H X) : Paired H Y := by
  obtain ⟨D,u,v,e,nu,nv,rfl,rfl⟩ := split_step H m
  obtain ⟨f,w,i⟩ := h
  let g := fun x => if x = v then u else f x
  have gv : g v = u := by simp [g]
  have gd : ∀ x, D x → g x = f x := by
    intro x dx
    have ne : x ≠ v := fun eq => nv (eq ▸ dx)
    simp [g,ne]
  have ngu : ∀ x, D x → g x ≠ u := by
    intro x dx gu
    have edge := w x (.inl dx)
    rw [← gd x dx,gu] at edge
    exact m.1 x u (.inl dx) (.inr rfl) edge
  refine ⟨g,?_,?_⟩
  · intro x hx
    rcases hx with dx|rfl
    · rw [gd x dx]
      exact w x (.inl dx)
    · rw [gv]
      exact H.sym _ _ e
  · intro x y hx hy eq
    rcases hx with dx|rfl <;> rcases hy with dy|rfl
    · rw [gd x dx,gd y dy] at eq
      exact i x y (.inl dx) (.inl dy) eq
    · exact False.elim (ngu x dx (eq.trans gv))
    · exact False.elim (ngu y dy (eq.symm.trans gv))
    · rfl

theorem reverse_step (m : Step H.E X Y) : Step H.E Y X := by
  obtain ⟨a,b,u,v,e,i,j,k,l,r⟩ := m
  exact ⟨b,a,v,u,H.sym _ _ e,k,l,i,j,fun x xv xu => (r x xu xv).symm⟩

noncomputable def branch : Branch where
  State := Placement H
  count := fun X => count H X.val
  Clear := fun X => Clear H X.val
  Matched := fun X => Paired H X.val
  slide := fun X Y => Step H.E X.val Y.val
  insert := fun X Y => Put H X.val Y.val
  sym := fun _ _ => reverse_step H
  size := fun _ _ => slide_count H
  inc := fun _ _ => insert_count H
  preserve := fun _ _ => paired_slide H

/-- The two tree results used to construct the abstract profile. -/
structure TreeFacts : Prop where
  visits : ∀ X, Indep H.E X → Paired H X → 0 < count H X → ∀ v, Support H.E X v
  group : ∀ X Y, Indep H.E X → Indep H.E Y → Paired H X → Paired H Y →
    count H X = count H Y → Path H.E X Y

/-- A is an attained maximum over matched states avoiding the boundary. -/
def MaxClear (A : Nat) : Prop :=
  (∀ X, Indep H.E X → Clear H X → Paired H X → count H X ≤ A) ∧
  ∃ X, Indep H.E X ∧ Clear H X ∧ Paired H X ∧ count H X = A

/-- The flag tests the additional vacancy condition at a boundary vertex. -/
def Space (A : Nat) : Prop :=
  ∃ X, Indep H.E X ∧ Clear H X ∧ Paired H X ∧ count H X = A ∧
    ∃ b, H.boundary b ∧ ∀ x, X x → ¬H.E x b

theorem to_walk (p : Path H.E X Y) (ix : Indep H.E X) (iy : Indep H.E Y) :
    Walk (branch H).slide (⟨X,ix⟩ : Placement H) (⟨Y,iy⟩ : Placement H) := by
  induction p with
  | refl => exact .refl
  | next _ e ih => exact .next (ih e.1) e

theorem connected (h : TreeFacts H) : Connected (branch H) := by
  rintro ⟨X,ix⟩ ⟨Y,iy⟩ ⟨_,mx⟩ ⟨_,my⟩ eq
  exact to_walk H (h.group X Y ix iy mx my eq) ix iy

theorem trim (j d : Nat) (ix : Indep H.E X) (cx : Clear H X) (mx : Paired H X)
    (n : count H X = j+d) :
    ∃ Y, Indep H.E Y ∧ Clear H Y ∧ Paired H Y ∧ count H Y = j := by
  induction d generalizing X with
  | zero => exact ⟨X,ix,cx,mx,n⟩
  | succ d ih =>
    have pos : 0 < count H X := by omega
    obtain ⟨b,xb⟩ := tally_pos pos
    let D := fun x => X x ∧ x ≠ b
    have nd : ¬ D b := fun h => h.2 rfl
    have e : adjoin D b = X := by
      funext x
      by_cases eg : x = b
      · subst x
        simp [adjoin,xb]
      · simp [adjoin,D,eg]
    have m : count H (adjoin D b) = count H D + 1 :=
      tally_add H.once (H.complete _) nd
    rw [e] at m
    exact ih (X := D) (fun u v a b => ix u v a.1 b.1)
      (fun x dx => cx x dx.1) (paired_subset H mx (fun _ dx => dx.1)) (by omega)

theorem space_iff {A : Nat} :
    Space H A ↔ ∃ b c, Ready (branch H) b ∧ (branch H).count b = A ∧
      (branch H).insert b c := by
  constructor
  · rintro ⟨X,ix,cx,mx,n,b,hb,openAt⟩
    have i : Indep H.E (adjoin X b) := by
      intro x y hx hy
      rcases hx with xx|rfl <;> rcases hy with yy|rfl
      · exact ix x y xx yy
      · exact openAt _ xx
      · exact fun edge => openAt _ yy (H.sym _ _ edge)
      · exact H.irr _
    exact ⟨(⟨X,ix⟩ : Placement H),(⟨adjoin X b,i⟩ : Placement H),
      ⟨cx,mx⟩,n,b,hb,fun h => cx b h hb,rfl⟩
  · rintro ⟨⟨X,ix⟩,⟨Y,iy⟩,⟨cx,mx⟩,n,z,hz,_,e⟩
    change Y = adjoin X z at e
    subst Y
    exact ⟨X,ix,cx,mx,n,z,hz,fun x xx => iy x z (.inl xx) (.inr rfl)⟩

theorem remove_boundary (ix : Clear H X) (mx : Paired H X)
    (e : Step H.E X Y) (hit : ¬Clear H Y) :
    ∃ D, Indep H.E D ∧ Clear H D ∧ Paired H D ∧ Put H D Y := by
  obtain ⟨D,u,v,_,_,nv,rfl,rfl⟩ := split_step H e
  have clearD : Clear H D := fun x h => ix x (.inl h)
  have bv : H.boundary v := by
    apply Classical.byContradiction
    intro no
    apply hit
    intro x h
    rcases h with d|rfl
    · exact clearD x d
    · exact no
  exact ⟨D,fun x y dx dy => e.1 x y (.inl dx) (.inl dy),clearD,
        paired_subset H mx (fun _ dx => .inl dx),v,bv,nv,rfl⟩

theorem profile {A : Nat} (h : TreeFacts H) (maximum : MaxClear H A) :
    Profile (branch H) A (Space H A) := by
  constructor
  · rintro ⟨X,ix⟩ ⟨cx,mx⟩
    exact maximum.1 X ix cx mx
  · intro j le
    obtain ⟨X,ix,cx,mx,n⟩ := maximum.2
    obtain ⟨Y,iy,cy,my,m⟩ := trim H j (A-j) ix cx mx (by omega)
    exact ⟨(⟨Y,iy⟩ : Placement H),⟨cy,my⟩,m⟩
  · exact space_iff H
  · rintro ⟨X,ix⟩ mx pos
    obtain ⟨b,hb⟩ := H.nonempty
    obtain ⟨Y,p,yb⟩ := h.visits X ix mx pos b
    have iy : Indep H.E Y := by
      cases p with
      | refl => exact ix
      | next _ e => exact e.2.1
    exact ⟨(⟨Y,iy⟩ : Placement H),to_walk H p ix iy,fun cy => cy b yb hb⟩
  · rintro ⟨X,_⟩ ⟨Y,_⟩ ⟨cx,mx⟩ e hit
    obtain ⟨D,id,cd,md,i⟩ := remove_boundary H cx mx e hit
    exact ⟨(⟨D,id⟩ : Placement H),⟨cd,md⟩,i⟩

#print axioms tally_congr
#print axioms tally_add
#print axioms tally_pos
#print axioms insert_count
#print axioms split_step
#print axioms slide_count
#print axioms paired_subset
#print axioms paired_slide
#print axioms reverse_step
#print axioms to_walk
#print axioms connected
#print axioms trim
#print axioms space_iff
#print axioms remove_boundary
#print axioms profile
end Cactus.Concrete

namespace Cactus.Concrete
open Cactus.Replay
open Classical

variable {V : Type} (H : Side V) {X Y : V → Prop}

/-- No neighbor of a blocked subset can accept its first departing token. -/
def Blocked (E : V → V → Prop) (D : V → Prop) : Prop :=
  ∀ x y, D x → E x y → ∃ z, D z ∧ z ≠ x ∧ E z y

theorem extend_pairing {x y : V} (edge : H.E x y)
    (unique : ∀ z, X z → z ≠ x → ¬H.E z y)
    (h : Paired H (fun z => X z ∧ z ≠ x)) : Paired H X := by
  obtain ⟨f,w,i⟩ := h
  let g := fun z => if z = x then y else f z
  have gx : g x = y := by simp [g]
  have no : ∀ z, X z → z ≠ x → g z ≠ y := by
    intro z xz ne eq
    have e := w z ⟨xz,ne⟩
    have gf : g z = f z := by simp [g,ne]
    exact unique z xz ne ((gf.symm.trans eq) ▸ e)
  refine ⟨g,?_,?_⟩
  · intro z xz
    by_cases ne : z = x
    · subst z
      rw [gx]
      exact edge
    · simpa [g,ne] using w z ⟨xz,ne⟩
  · intro z u xz xu eq
    by_cases a : z = x
    · subst z
      by_cases b : u = x
      · exact b.symm
      · exact False.elim (no u xu b (eq.symm.trans gx))
    · by_cases b : u = x
      · subst u
        exact False.elim (no z xz a (eq.trans gx))
      · apply i z u ⟨xz,a⟩ ⟨xu,b⟩
        simpa [g,a,b] using eq

theorem obstruct_aux (n : Nat) (size : count H X ≤ n) (bad : ¬ Paired H X) :
    ∃ D, InRegion X D ∧ (∃ x, D x) ∧ Blocked H.E D := by
  have nonempty : ∃ x, X x := by
    apply Classical.byContradiction
    intro no
    apply bad
    exact ⟨id,fun x xx => False.elim (no ⟨x,xx⟩), fun _ _ _ _ h => h⟩
  induction n generalizing X with
  | zero =>
    obtain ⟨x,hx⟩ := nonempty
    let D := fun z => X z ∧ z ≠ x
    have eq : adjoin D x = X := by
      funext y
      by_cases h : y = x
      · subst y
        simp [adjoin,hx]
      · simp [adjoin,D,h]
    have n : count H (adjoin D x) = count H D + 1 :=
      tally_add H.once (H.complete _) (fun h => h.2 rfl)
    rw [eq] at n
    omega
  | succ n ih =>
    by_cases blocked : Blocked H.E X
    · exact ⟨X,fun _ h => h,nonempty,blocked⟩
    unfold Blocked at blocked
    simp only [not_forall] at blocked
    obtain ⟨x,y,hx,e,no⟩ := blocked
    let D := fun z => X z ∧ z ≠ x
    have badD : ¬ Paired H D := by
      intro h
      exact bad (extend_pairing H e (fun z xz ne e' => no ⟨z,xz,ne,e'⟩) h)
    have nonemptyD : ∃ x, D x := by
      apply Classical.byContradiction
      intro none
      exact badD ⟨id,fun z dz => False.elim (none ⟨z,dz⟩),fun _ _ _ _ h => h⟩
    have eq : adjoin D x = X := by
      funext y
      by_cases h : y = x
      · subst y
        simp [adjoin,hx]
      · simp [adjoin,D,h]
    have m : count H (adjoin D x) = count H D + 1 :=
      tally_add H.once (H.complete _) (fun h => h.2 rfl)
    rw [eq] at m
    obtain ⟨Z,sub,hit,locked⟩ := ih (X := D) (by omega) badD nonemptyD
    exact ⟨Z,fun z h => (sub z h).1,hit,locked⟩

theorem obstruct (bad : ¬ Paired H X) :
    ∃ D, InRegion X D ∧ (∃ x, D x) ∧ Blocked H.E D :=
  obstruct_aux H _ (Nat.le_refl _) bad

variable {E : V → V → Prop} {D : V → Prop}

theorem fixed (locked : Blocked E D) (sub : InRegion X D) (p : Path E X Y) :
    InRegion Y D := by
  induction p with
  | refl => exact sub
  | @next J K _ e ih =>
    obtain ⟨_,ik,u,v,edge,_,jv,kv,_,rest⟩ := e
    intro x dx
    have xv : x ≠ v := fun eq => jv (eq ▸ ih x dx)
    by_cases h : x = u
    · subst x
      obtain ⟨z,dz,zu,ev⟩ := locked u v dx edge
      have zv : z ≠ v := fun eq => jv (eq ▸ ih z dz)
      exact False.elim (ik z v ((rest z zu zv).mp (ih z dz)) kv ev)
    · exact (rest x h xv).mp (ih x dx)

theorem no_access (locked : Blocked E D) (sub : InRegion X D)
    {x y : V} (dx : D x) (edge : E x y) (ix : Indep E X) :
    ¬Support E X y := by
  rintro ⟨Y,p,yy⟩
  have iy : Indep E Y := by
    cases p with
    | refl => exact ix
    | next _ e => exact e.2.1
  exact iy x y (fixed locked sub p x dx) yy edge

/-- Embedding a branch in a graph only adds neighbors at boundary
vertices. A full class has a matched restriction whenever clear. -/
theorem clear_of_full {W : Type} {G : W → W → Prop} (e : V → W)
    (inj : ∀ x y, e x = e y → x = y)
    (edges : ∀ x y, H.E x y → G (e x) (e y))
    (internal : ∀ x y, ¬H.boundary x → G (e x) y → ∃ z, H.E x z ∧ y = e z)
    (nonisolated : ∀ x, ∃ y, H.E x y)
    {I : W → Prop} (ii : Indep G I) (full : ∀ y, Support G I y)
    (clear : Clear H (fun x => I (e x))) : Paired H (fun x => I (e x)) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨D,s,⟨x,dx⟩,locked⟩ := obstruct H bad
  let Z : W → Prop := fun w => ∃ z, D z ∧ w = e z
  have sub : InRegion I Z := by
    rintro w ⟨z,dz,rfl⟩
    exact s z dz
  have block : Blocked G Z := by
    rintro w y ⟨a,da,rfl⟩ edge
    obtain ⟨b,ab,rfl⟩ := internal a y (clear a (s a da)) edge
    obtain ⟨z,dz,ne,zb⟩ := locked a b da ab
    exact ⟨e z,⟨z,dz,rfl⟩,fun eq => ne (inj _ _ eq),edges z b zb⟩
  obtain ⟨y,xy⟩ := nonisolated x
  exact no_access block sub ⟨x,dx,rfl⟩ (edges x y xy) ii (full (e y))

/-- The concrete branch inputs to the two-sided crossing replay.
TreeFacts and the two matching optima are supplied by the paper. -/
theorem concrete_replay {W : Type} (K : Side W) (h : TreeFacts H) (g : TreeFacts K)
    {A : Nat} (mh : MaxClear H A) (mk : MaxClear K A) (flag : Space H A ↔ Space K A)
    {R : Exterior} {E : R.State → R.State → Prop}
    {s t u : Pos (branch H) R} {a b : Pos (branch K) R}
    (hs : Anchor E s) (ht : Anchor E t)
    (w : Walk (Move E) s u) (v : Walk (Move E) u t)
    (fa : Fits s a) (fb : Fits t b) :
    ∃ c : Pos (branch K) R, c.outside = u.outside ∧ (u.onPort = false → c.onPort = false) ∧
      Walk (Move E) a c ∧ Walk (Move E) c b := by
  have pr : Profile (branch K) A (Space H A) := by
    rw [propext flag]
    exact profile K g mk
  exact crossing_replay (profile H h mh) pr (connected K g) hs ht w v fa fb

#print axioms extend_pairing
#print axioms obstruct_aux
#print axioms obstruct
#print axioms fixed
#print axioms no_access
#print axioms clear_of_full
#print axioms concrete_replay
end Cactus.Concrete

namespace Cactus.Concrete
variable {V : Type} (H : Side V) {X Y : V → Prop}

/-- It suffices that the region is a union of components of the induced
support. No edges across the region among support vertices are allowed. -/
def ClosedOn (X : V → Prop) (L : List V) : Prop :=
  ∀ x y, Support H.E X x → Support H.E X y → H.E x y → (x ∈ L ↔ y ∈ L)

theorem count_region {L : List V} (nd : L.Nodup) (closed : ClosedOn H X L)
    (p : Path H.E X Y) : tally X L = tally Y L := by
  induction p with
  | refl => rfl
  | @next J K r e ih =>
    refine ih.trans ?_
    have q := Path.next r e
    obtain ⟨D,u,v,uv,nu,nv,rfl,rfl⟩ := split_step H e
    have same := closed u v ⟨_,r,.inr rfl⟩ ⟨_,q,.inr rfl⟩ uv
    by_cases inside : u ∈ L
    · exact (tally_add nd inside nu).trans (tally_add nd (same.mp inside) nv).symm
    · apply tally_congr
      intro x hx
      have xu : x ≠ u := fun h => inside (h ▸ hx)
      have xv : x ≠ v := fun h => inside (same.mpr (h ▸ hx))
      simp [adjoin,xu,xv]

#print axioms count_region
end Cactus.Concrete
/-! Passage from the full-class uniqueness lemma to the decision
criterion. The connected full-class uniqueness lemma and the graph
decomposition needed to establish it are proved in the paper. -/
namespace Cactus.Concrete
open Classical

variable {V : Type} (H : Side V)
variable {C S X Y Z : V → Prop}

def cut (C X : V → Prop) (x : V) := C x ∧ X x
def unite (X Y : V → Prop) (x : V) := X x ∨ Y x
def remainder (C X : V → Prop) (x : V) := ¬C x ∧ X x

def ClosedRegion (S C : V → Prop) : Prop :=
  ∀ x y, S x → S y → H.E x y → (C x ↔ C y)

theorem local_trans (p : LocalPath H.E S X Y) (q : LocalPath H.E S Y Z) :
    LocalPath H.E S X Z := by
  induction q with
  | refl => exact p
  | next _ e h ih => exact .next ih e h

theorem local_reverse (p : LocalPath H.E S X Y) : LocalPath H.E S Y X := by
  induction p with
  | refl h => exact .refl h
  | next q e h ih => exact local_trans H (.next (.refl h) (reverse_step H e)
      (inside H.E q)) ih

theorem within_support (p : Path H.E X Y) : LocalPath H.E (Support H.E X) X Y := by
  induction p with
  | refl => exact .refl (fun x xx => ⟨_,.refl,xx⟩)
  | next q e ih => exact .next ih e (fun x h => ⟨_,.next q e,h⟩)

theorem project_local (zone : ClosedRegion H S C) (p : LocalPath H.E S X Y) :
    LocalPath H.E C (cut C X) (cut C Y) := by
  induction p with
  | refl => exact .refl (fun _ z => z.1)
  | @next J K r e sub ih =>
    obtain ⟨ij,ik,u,v,uv,ju,jv,kv,ku,other⟩ := e
    have same := zone u v (inside H.E r u ju) (sub v kv) uv
    by_cases inC : C u
    · have cv := same.mp inC
      refine .next ih ⟨?_,?_,u,v,uv,⟨inC,ju⟩,fun h => jv h.2,⟨cv,kv⟩,fun h => ku h.2,?_⟩
        (fun _ h => h.1)
      · exact fun a b ha hb => ij a b ha.2 hb.2
      · exact fun a b ha hb => ik a b ha.2 hb.2
      · exact fun x xu xv => and_congr_right (fun _ => other x xu xv)
    · have eq : cut C J = cut C K := by
        funext x
        apply propext
        apply and_congr_right
        intro cx
        exact other x (fun xu => inC (xu ▸ cx)) (fun xv => inC (same.mpr (xv ▸ cx)))
      rw [← eq]
      exact ih

theorem full_projection (zone : ClosedRegion H S C) (sub : InRegion S C)
    (full : FullInside H.E X S) : FullInside H.E (cut C X) C := by
  intro x cx
  obtain ⟨J,p,h⟩ := full x (sub x cx)
  exact ⟨_,project_local H zone p,cx,h⟩

theorem supported : FullInside H.E X (Support H.E X) := by
  rintro x ⟨J,p,h⟩
  exact ⟨J,within_support H p,h⟩

theorem indep_join (zone : ClosedRegion H S C) (sub : InRegion S C)
    (sx : InRegion S X) (ix : Indep H.E X)
    (cy : InRegion C Y) (iy : Indep H.E Y) :
    Indep H.E (unite Y (remainder C X)) := by
  intro x y a b
  rcases a with yx|⟨nx,xx⟩ <;> rcases b with yy|⟨ny,xy⟩
  · exact iy x y yx yy
  · exact fun e => ny ((zone x y (sub x (cy x yx)) (sx y xy) e).mp (cy x yx))
  · exact fun e => nx ((zone x y (sx x xx) (sub y (cy y yy)) e).mpr (cy y yy))
  · exact ix x y xx xy

theorem join_component (zone : ClosedRegion H S C) (sub : InRegion S C)
    (sx : InRegion S X) (ix : Indep H.E X)
    (p : LocalPath H.E C (cut C X) Y) :
    LocalPath H.E S X (unite Y (remainder C X)) := by
  induction p with
  | refl =>
    have eq : unite (cut C X) (remainder C X) = X := by
      funext x
      by_cases c : C x <;> simp [unite,cut,remainder,c]
    rw [eq]
    exact .refl sx
  | @next J K r e k ih =>
    have j := inside H.E r
    obtain ⟨ij,ik,u,v,uv,ju,jv,kv,ku,other⟩ := e
    refine .next ih ⟨indep_join H zone sub sx ix j ij,indep_join H zone sub sx ix k ik,
      u,v,uv,.inl ju,?_,.inl kv,?_,?_⟩ ?_
    · exact fun h => h.elim jv (fun h => h.1 (k _ kv))
    · exact fun h => h.elim ku (fun h => h.1 (j _ ju))
    · exact fun x xu xv => or_congr (other x xu xv) Iff.rfl
    · exact fun x h => h.elim (fun a => sub x (k x a)) (fun b => sx x b.2)

/-- Local targets can be achieved simultaneously on a finite family
of closed regions. This version permits overlapping regions when their
target comes from a single global assignment. -/
theorem assemble (regions : List (V → Prop)) (ix : Indep H.E X) (sx : InRegion S X)
    (hyp : ∀ C ∈ regions, ClosedRegion H S C ∧ InRegion S C ∧
        LocalPath H.E C (cut C X) (cut C Y)) :
    ∃ Z, LocalPath H.E S X Z ∧ ∀ C ∈ regions, ∀ x, C x → (Z x ↔ Y x) := by
  induction regions with
  | nil => exact ⟨X,.refl sx,by simp⟩
  | cons C L ih =>
    obtain ⟨Z,p,agree⟩ := ih (fun D mem => hyp D (List.mem_cons_of_mem _ mem))
    obtain ⟨zone,sub,t⟩ := hyp C List.mem_cons_self
    have z := local_trans H (local_reverse H (project_local H zone p)) t
    have change := join_component H zone sub (inside H.E p)
                    (remains_independent H.E ix p) z
    refine ⟨_,local_trans H p change,?_⟩
    intro D mem x dx
    by_cases cx : C x
    · simp [unite,remainder,cut,cx]
    · have tail : D ∈ L := (List.mem_cons.mp mem).resolve_left (fun e => cx (e ▸ dx))
      simpa [unite,remainder,cut,cx] using agree D tail x dx

theorem solve_regions (regions : List (V → Prop)) (ix : Indep H.E X)
    (sx : InRegion S X) (sy : InRegion S Y)
    (cover : ∀ x, S x → ∃ C ∈ regions, C x)
    (hyp : ∀ C ∈ regions, ClosedRegion H S C ∧ InRegion S C ∧
         LocalPath H.E C (cut C X) (cut C Y)) : LocalPath H.E S X Y := by
  obtain ⟨Z,p,agree⟩ := assemble H regions ix sx hyp
  have eq : Z = Y := by
    funext x
    apply propext
    by_cases present : S x
    · obtain ⟨C,m,cx⟩ := cover x present
      exact agree C m x cx
    · exact ⟨fun zx => False.elim (present (inside H.E p x zx)),
             fun yx => False.elim (present (sy x yx))⟩
  exact eq ▸ p

def members (L : List V) (x : V) := x ∈ L

/-- The uniqueness statement supplied per component by the graph
induction. A list enumerates the vertices of that component once. -/
def UniqueFull (L : List V) : Prop :=
  ∀ I J, Indep H.E I → Indep H.E J →
    InRegion (members L) I → InRegion (members L) J →
    FullInside H.E I (members L) → FullInside H.E J (members L) →
    tally I L = tally J L → LocalPath H.E (members L) I J

theorem tally_cut (L : List V) (I : V → Prop) :
    tally (cut (members L) I) L = tally I L := by
  apply tally_congr
  intro x mem
  exact ⟨fun h => h.2,fun h => ⟨mem,h⟩⟩

/-- Conditional reduction from uniqueness on full components to the
criterion for arbitrary placements. -/
theorem criterion (parts : List (List V)) (ix : Indep H.E X) (iy : Indep H.E Y)
    (cover : ∀ x, Support H.E X x → ∃ L ∈ parts, x ∈ L)
    (blocks : ∀ L ∈ parts, L.Nodup ∧ ClosedRegion H (Support H.E X) (members L) ∧
                           InRegion (Support H.E X) (members L) ∧ UniqueFull H L) :
    Path H.E X Y ↔ Support H.E X = Support H.E Y ∧
                       ∀ L ∈ parts, tally X L = tally Y L := by
  constructor
  · intro p
    refine ⟨same_support H.E H.sym p,?_⟩
    intro L mem
    obtain ⟨nd,z,_⟩ := blocks L mem
    exact count_region H nd z p
  · rintro ⟨eq,counts⟩
    have sx : InRegion (Support H.E X) X := fun x xx => ⟨X,.refl,xx⟩
    have sy : InRegion (Support H.E X) Y := by
      rw [eq]
      exact fun _ h => ⟨_,.refl,h⟩
    have fy : FullInside H.E Y (Support H.E X) := by
      rw [eq]
      exact supported H
    apply forget H.E
    apply solve_regions H (parts.map members) ix sx sy
    · intro x xx
      obtain ⟨L,mem,h⟩ := cover x xx
      exact ⟨_,List.mem_map.mpr ⟨L,mem,rfl⟩,h⟩
    · intro C mem
      obtain ⟨L,m,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,z,sub,uniq⟩ := blocks L m
      refine ⟨z,sub,uniq _ _ (fun x y a b => ix x y a.2 b.2)
                (fun x y a b => iy x y a.2 b.2) (fun _ a => a.1) (fun _ b => b.1)
                (full_projection H z sub (supported H)) (full_projection H z sub fy) ?_⟩
      rw [tally_cut,tally_cut]
      exact counts L m

#print axioms local_trans
#print axioms local_reverse
#print axioms within_support
#print axioms project_local
#print axioms full_projection
#print axioms supported
#print axioms indep_join
#print axioms join_component
#print axioms assemble
#print axioms solve_regions
#print axioms tally_cut
#print axioms criterion
end Cactus.Concrete

namespace Cactus.Concrete
open Classical

variable {V : Type} (H : Side V)
variable {C D S X Y : V → Prop} {v : V}

/-- Contacts with the exterior vertex v. -/
def Touch (X : V → Prop) (v : V) : Prop := ∃ x, X x ∧ H.E x v

def Avoidable (C X : V → Prop) (v : V) : Prop :=
  ∃ Y, LocalPath H.E C (cut C X) Y ∧ ¬Touch H Y v

def AtMostTwo (C : V → Prop) (v : V) : Prop :=
  ∀ x y z, C x → C y → C z → H.E x v → H.E y v → H.E z v →
    x = y ∨ x = z ∨ y = z

/-- This weak consequence of component connectedness covers singletons. -/
def NeighborIfDistinct (C : V → Prop) : Prop :=
  ∀ x y, C x → C y → x ≠ y → ∃ z, C z ∧ H.E z x

theorem first_touch (p : LocalPath H.E C X Y) (start : ¬Touch H X v)
    (hit : Touch H Y v) :
    ∃ Z, LocalPath H.E C X Z ∧ OneNeighbor H.E Z v := by
  induction p with
  | refl => exact False.elim (start hit)
  | @next J K r e sub ih =>
    by_cases earlier : Touch H J v
    · exact ih earlier
    refine ⟨K,.next r e sub,?_⟩
    obtain ⟨_,_,a,b,_,_,_,_,ka,rest⟩ := e
    have unique : ∀ x, K x → H.E x v → x = b := by
      intro x kx edge
      apply Classical.byContradiction
      intro ne
      have xa : x ≠ a := fun eq => ka (eq ▸ kx)
      exact earlier ⟨x,(rest x xa ne).mpr kx,edge⟩
    obtain ⟨x,kx,edge⟩ := hit
    exact ⟨x,kx,edge,fun y ky ey => (unique y ky ey).trans (unique x kx edge).symm⟩

theorem get_one (ic : Indep H.E (cut C X)) (full : FullInside H.E (cut C X) C)
    (small : AtMostTwo H C v) (neighbor : NeighborIfDistinct H C)
    (marked : Touch H C v) :
    ∃ Z, LocalPath H.E C (cut C X) Z ∧ OneNeighbor H.E Z v := by
  obtain ⟨x,cx,ex⟩ := marked
  obtain ⟨J,p,jx⟩ := full x cx
  by_cases can : Avoidable H C X v
  · obtain ⟨B,q,clear⟩ := can
    obtain ⟨Z,r,one⟩ :=
      first_touch H (local_trans H (local_reverse H q) p) clear ⟨x,jx,ex⟩
    exact ⟨Z,local_trans H q r,one⟩
  by_cases extra : ∃ y, C y ∧ H.E y v ∧ x ≠ y
  · obtain ⟨y,cy,_,xy⟩ := extra
    obtain ⟨z,cz,ez⟩ := neighbor x y cx cy xy
    obtain ⟨K,q,kz⟩ := full z cz
    have no : ¬K x := fun kx => remains_independent H.E ic q z x kz kx ez
    have contact : Touch H K v := by
      apply Classical.byContradiction
      exact fun h => can ⟨K,q,h⟩
    obtain ⟨a,ka,ea⟩ := contact
    refine ⟨K,q,a,ka,ea,?_⟩
    intro b kb eb
    rcases small x b a cx (inside H.E q b kb) (inside H.E q a ka) ex eb ea with e|e|e
    · exact False.elim (no (e.symm ▸ kb))
    · exact False.elim (no (e.symm ▸ ka))
    · exact e
  · refine ⟨J,p,x,jx,ex,?_⟩
    intro y jy ey
    apply Classical.byContradiction
    exact fun ne => extra ⟨y,inside H.E p y jy,ey,Ne.symm ne⟩

/-- The component conditions for a proposed addition to S. -/
structure Regions (S : V → Prop) (parts : List (V → Prop)) (v : V) : Prop where
  cover : ∀ x, S x → ∃ C ∈ parts, C x
  unique : ∀ C ∈ parts, ∀ D ∈ parts, ∀ x, C x → D x → C = D
  sub : ∀ C ∈ parts, InRegion S C
  closed : ∀ C ∈ parts, ClosedRegion H S C
  small : ∀ C ∈ parts, AtMostTwo H C v
  neighbor : ∀ C ∈ parts, NeighborIfDistinct H C

/-- One marked component is designated to supply the arrival. All
other components must be able to leave their marked vertices vacant. -/
def Test (parts : List (V → Prop)) (X : V → Prop) (v : V) : Prop :=
  ∃ C ∈ parts, Touch H C v ∧ ∀ D ∈ parts, D ≠ C → Avoidable H D X v

theorem expansion_test {parts : List (V → Prop)}
    (r : Regions H S parts v) (out : ¬ S v) (ix : Indep H.E X)
    (sx : InRegion S X) (full : FullInside H.E X S) :
    CanAdd H.E X S v ↔ Test H parts X v := by
  constructor
  · rintro ⟨_,J,p,a,ja,ea,one⟩
    obtain ⟨C,m,ca⟩ := r.cover a (inside H.E p a ja)
    refine ⟨C,m,⟨a,ca,ea⟩,?_⟩
    intro D n ne
    refine ⟨_,project_local H (r.closed D n) p,?_⟩
    rintro ⟨x,⟨dx,jx⟩,ex⟩
    exact ne (r.unique D n C m a ((one x jx ex) ▸ dx) ca)
  · rintro ⟨C,m,hit,can⟩
    have fc := full_projection H (r.closed C m) (r.sub C m) full
    obtain ⟨J,p,a,ja,ea,one⟩ :=
      get_one H (fun x y xx yy => ix x y xx.2 yy.2) fc (r.small C m) (r.neighbor C m) hit
    have all : ∀ D ∈ parts, ∃ Z, LocalPath H.E D (cut D X) Z ∧
        (D = C → Z a) ∧ (∀ x, Z x → H.E x v → x = a) := by
      intro D n
      by_cases eq : D = C
      · subst D
        exact ⟨J,p,fun _ => ja,one⟩
      · obtain ⟨K,q,no⟩ := can D n eq
        exact ⟨K,q,fun h => False.elim (eq h),
               fun x kx ex => False.elim (no ⟨x,kx,ex⟩)⟩
    let pick (D : V → Prop) (n : D ∈ parts) := Classical.choose (all D n)
    have spec (D : V → Prop) (n : D ∈ parts) :=
      Classical.choose_spec (all D n)
    let Z := fun x => ∃ D, ∃ n : D ∈ parts, pick D n x
    have sz : InRegion S Z := by
      rintro x ⟨D,n,dx⟩
      exact r.sub D n x (inside H.E (spec D n).1 x dx)
    have restricted (D : V → Prop) (n : D ∈ parts) : cut D Z = pick D n := by
      funext x
      apply propext
      constructor
      · rintro ⟨dx,B,k,hb⟩
        have eq := r.unique B k D n x (inside H.E (spec B k).1 x hb) dx
        subst B
        exact hb
      · intro h
        exact ⟨inside H.E (spec D n).1 x h,D,n,h⟩
    have walk : LocalPath H.E S X Z := by
      refine solve_regions H parts ix sx sz r.cover ?_
      intro D n
      rw [restricted D n]
      exact ⟨r.closed D n,r.sub D n,(spec D n).1⟩
    refine ⟨out,Z,walk,a,⟨C,m,(spec C m).2.1 rfl⟩,ea,?_⟩
    rintro x ⟨D,n,dx⟩ ex
    exact (spec D n).2.2 x dx ex

#print axioms first_touch
#print axioms get_one
#print axioms expansion_test
end Cactus.Concrete

namespace Cactus.Concrete
open Classical
variable {V : Type} (H : Side V)
variable {X Y S : V → Prop} {A : Nat}

theorem tally_upper (X : V → Prop) (xs : List V) : tally X xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [tally,List.length_cons]
    split <;> omega

theorem path_count (p : Path H.E X Y) : count H X = count H Y := by
  induction p with
  | refl => rfl
  | next _ e ih => exact ih.trans (slide_count H e)

theorem path_paired (mx : Paired H X) (p : Path H.E X Y) : Paired H Y := by
  induction p with
  | refl => exact mx
  | next _ e ih => exact paired_slide H e ih

theorem full_paired (nonisolated : ∀ x, ∃ y, H.E x y) (ix : Indep H.E X)
    (full : ∀ x, Support H.E X x) : Paired H X := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨D,s,⟨x,dx⟩,blocked⟩ := obstruct H bad
  obtain ⟨y,e⟩ := nonisolated x
  exact no_access blocked s dx e ix (full y)

/-- The last comparison after all cycles away from the marked path
have been eliminated. The matching optimum is a separate input. -/
theorem vacancy_test (h : TreeFacts H) (nonisolated : ∀ x, ∃ y, H.E x y)
    (maximum : MaxClear H A) (ix : Indep H.E X) (full : ∀ x, Support H.E X x) :
    (∃ Y, Path H.E X Y ∧ Clear H Y) ↔ count H X ≤ A := by
  have mx := full_paired H nonisolated ix full
  constructor
  · rintro ⟨Y,p,c⟩
    rw [path_count H p]
    have iy : Indep H.E Y := by
      cases p with
      | refl => exact ix
      | next _ e => exact e.2.1
    exact maximum.1 Y iy c (path_paired H mx p)
  · intro le
    obtain ⟨Z,iz,cz,mz,n⟩ := maximum.2
    obtain ⟨Y,iy,cy,my,ny⟩ := trim H (count H X) (A - count H X) iz cz mz (by omega)
    exact ⟨Y,h.group X Y ix iy mx my ny.symm,cy⟩

/-- Bounded iteration with an arbitrary choice of a valid next vertex.
Classical choice only specifies the expansion step. This definition
does not compute a vacancy oracle. -/
noncomputable def saturate (X : V → Prop) : Nat → (V → Prop) → (V → Prop)
  | 0, C => C
  | n+1, C =>
    if h : ∃ v, CanAdd H.E X C v then
      saturate X n (adjoin C (choose h))
    else C

theorem saturation_stops (n : Nat) (room : H.vertices.length ≤ n + count H S)
    (growth : Grown H.E X S) : Grown H.E X (saturate H X n S) ∧
       ∀ v, ¬CanAdd H.E X (saturate H X n S) v := by
  induction n generalizing S with
  | zero =>
    rw [saturate]
    refine ⟨growth,?_⟩
    intro v h
    have e : count H (adjoin S v) = count H S + 1 :=
      tally_add H.once (H.complete _) h.1
    have upper : count H (adjoin S v) ≤ H.vertices.length :=
      tally_upper _ _
    omega
  | succ n ih =>
    rw [saturate]
    split
    · rename_i h
      have valid := choose_spec h
      have e : count H (adjoin S (choose h)) = count H S + 1 :=
        tally_add H.once (H.complete _) valid.1
      exact ih (by omega) (.more growth valid)
    · rename_i none
      exact ⟨growth,fun x add => none ⟨x,add⟩⟩

theorem saturation_correct (ix : Indep H.E X) :
    saturate H X H.vertices.length X = Support H.E X := by
  obtain ⟨g,stop⟩ := saturation_stops H H.vertices.length
    (Nat.le_add_right _ (count H X)) (.init : Grown H.E X X)
  exact support_exact H.E H.sym H.irr ix g stop

#print axioms tally_upper
#print axioms path_count
#print axioms path_paired
#print axioms full_paired
#print axioms vacancy_test
#print axioms saturation_stops
#print axioms saturation_correct
end Cactus.Concrete

namespace Cactus.Concrete
open Classical
variable {V : Type} (H : Side V) {X : V → Prop} {A : Nat}

/-- All vertices used by a particular choice of partners. -/
def endpoints (X : V → Prop) (f : V → V) (x : V) : Prop :=
  X x ∨ ∃ u, X u ∧ f u = x

theorem endpoints_count_aux (n : Nat) (size : count H X ≤ n) (ix : Indep H.E X)
    (f : V → V) (adj : ∀ x, X x → H.E x (f x))
    (inj : ∀ x y, X x → X y → f x = f y → x = y) :
    count H (endpoints X f) = 2 * count H X := by
  induction n generalizing X with
  | zero =>
    have empty : ∀ x, ¬X x := by
      intro x xx
      let D := fun z => X z ∧ z ≠ x
      have e : adjoin D x = X := by
        funext z
        by_cases h : z = x
        · subst z
          simp [adjoin,xx]
        · simp [adjoin,D,h]
      have m : count H (adjoin D x) = count H D + 1 :=
        tally_add H.once (H.complete _) (fun h => h.2 rfl)
      rw [e] at m
      omega
    have eq : endpoints X f = X := by
      funext x
      simp [endpoints,empty]
    rw [eq]
    omega
  | succ n ih =>
    by_cases zero : count H X = 0
    · exact ih (X := X) (by omega) ix adj inj
    have positive : 0 < count H X := by omega
    obtain ⟨x,xx⟩ := tally_pos positive
    let D := fun z => X z ∧ z ≠ x
    have e : adjoin D x = X := by
      funext z
      by_cases h : z = x
      · subst z
        simp [adjoin,xx]
      · simp [adjoin,D,h]
    have m : count H (adjoin D x) = count H D + 1 :=
      tally_add H.once (H.complete _) (fun h => h.2 rfl)
    rw [e] at m
    have old := ih (X := D) (by omega) (fun u v a b => ix u v a.1 b.1)
                   (fun u a => adj u a.1) (fun u v a b => inj u v a.1 b.1)
    have free1 : ¬endpoints D f x := by
      rintro (dx|⟨u,du,eq⟩)
      · exact dx.2 rfl
      · have uv := adj u du.1
        rw [eq] at uv
        exact ix u x du.1 xx uv
    have free2 : ¬adjoin (endpoints D f) x (f x) := by
      rintro ((d|⟨u,du,eq⟩)|eq)
      · exact ix x (f x) xx d.1 (adj x xx)
      · exact du.2 (inj _ _ du.1 xx eq)
      · have edge := adj x xx
        rw [eq] at edge
        exact H.irr x edge
    have union : endpoints X f = adjoin (adjoin (endpoints D f) x) (f x) := by
      funext z
      apply propext
      constructor
      · rintro (xz|⟨u,xu,eq⟩)
        · by_cases zx : z = x
          · exact .inl (.inr zx)
          · exact .inl (.inl (.inl ⟨xz,zx⟩))
        · by_cases ux : u = x
          · subst u
            exact .inr eq.symm
          · exact .inl (.inl (.inr ⟨u,⟨xu,ux⟩,eq⟩))
      · rintro (((dz|⟨u,du,eq⟩)|h)|h)
        · exact .inl dz.1
        · exact .inr ⟨u,du.1,eq⟩
        · exact .inl (h.symm ▸ xx)
        · exact .inr ⟨x,xx,h.symm⟩
    have n1 : count H (adjoin (endpoints D f) x) = count H (endpoints D f) + 1 :=
      tally_add H.once (H.complete _) free1
    have n2 : count H (adjoin (adjoin (endpoints D f) x) (f x)) =
                count H (adjoin (endpoints D f) x) + 1 :=
      tally_add H.once (H.complete _) free2
    rw [union,n2,n1,old,m]
    omega

/-- The arithmetic bound on the number of vertices of the replacement. -/
theorem length_bound (m : MaxClear H A) :
    1 ≤ 2*A + (if Space H A then 1 else 0) ∧
        2*A + (if Space H A then 1 else 0) ≤ H.vertices.length := by
  obtain ⟨X,ix,cx,mx,n⟩ := m.2
  split
  · rename_i h
    obtain ⟨Y,iy,cy,⟨f,adj,inj⟩,ny,b,hb,avoid⟩ := h
    have eq := endpoints_count_aux H _ (Nat.le_refl _) iy f adj inj
    have free : ¬endpoints Y f b := by
      rintro (yb|⟨u,yu,eu⟩)
      · exact cy b yb hb
      · exact avoid u yu (eu ▸ adj u yu)
    have add : count H (adjoin (endpoints Y f) b) = count H (endpoints Y f) + 1 :=
      tally_add H.once (H.complete _) free
    have upper : count H (adjoin (endpoints Y f) b) ≤ H.vertices.length := tally_upper _ _
    omega
  · rename_i no
    have pos : A ≠ 0 := by
      intro zero
      obtain ⟨b,hb⟩ := H.nonempty
      apply no
      refine ⟨fun _ => False,fun _ _ h => False.elim h,fun _ h => False.elim h,
        ⟨id,fun _ h => False.elim h,fun _ _ _ _ e => e⟩,?_,b,hb,fun _ h => False.elim h⟩
      rw [zero]
      unfold count
      generalize H.vertices = L
      induction L with
      | nil => rfl
      | cons a xs ih => simp [tally,ih]
    obtain ⟨f,adj,inj⟩ := mx
    have eq := endpoints_count_aux H _ (Nat.le_refl _) ix f adj inj
    have upper : count H (endpoints X f) ≤ H.vertices.length := tally_upper _ _
    omega

#print axioms endpoints_count_aux
#print axioms length_bound
end Cactus.Concrete

namespace Cactus.Concrete
open Classical

/-- The replacement path has vertices numbered 0 through n-1. -/
def line (n : Nat) (positive : 0 < n) : Side (Fin n) where
  E := fun x y => x.val + 1 = y.val ∨ y.val + 1 = x.val
  sym := fun _ _ h => h.symm
  irr := by intro x e; omega
  vertices := List.finRange n
  complete := List.mem_finRange
  once := List.nodup_finRange n
  boundary := fun x => x.val = 0
  nonempty := ⟨⟨0,positive⟩,rfl⟩

theorem tally_map {V W : Type} (L : List V) (f : V → W) (X : W → Prop) :
    tally X (L.map f) = tally (fun v => X (f v)) L := by
  induction L with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,tally,ih]

theorem parity_counts (n : Nat) :
    tally (fun x : Fin n => x.val % 2 = 1) (List.finRange n) = n/2 ∧
    tally (fun x : Fin n => x.val % 2 = 0) (List.finRange n) = (n+1)/2 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have odd : (fun x : Fin n => x.succ.val % 2 = 1) =
        (fun x : Fin n => x.val % 2 = 0) := by
      funext x
      apply propext
      simp only [Fin.val_succ]
      omega
    have even : (fun x : Fin n => x.succ.val % 2 = 0) =
        (fun x : Fin n => x.val % 2 = 1) := by
      funext x
      apply propext
      simp only [Fin.val_succ]
      omega
    obtain ⟨a,b⟩ := ih
    rw [List.finRange_succ,tally,tally,tally_map,tally_map,odd,even,a,b]
    simp
    omega

variable {n : Nat} (positive : 0 < n)

theorem line_matching {X : Fin n → Prop} (clear : ∀ x, X x → x.val ≠ 0) :
    Paired (line n positive) X := by
  let f : Fin n → Fin n := fun x => ⟨x.val-1,by omega⟩
  refine ⟨f,?_,?_⟩
  · intro x xx
    have pos := clear _ xx
    right
    change x.val - 1 + 1 = x.val
    omega
  · intro x y xx yy eq
    have px := clear x xx
    have py := clear y yy
    have eq' : x.val - 1 = y.val - 1 := congrArg Fin.val eq
    exact Fin.ext (by omega)

theorem line_cap : MaxClear (line n positive) (n/2) := by
  constructor
  · rintro X ix _ ⟨f,adj,inj⟩
    have eq := endpoints_count_aux (line n positive) _ (Nat.le_refl _) ix f adj inj
    have lim : count (line n positive) (endpoints X f) ≤ (List.finRange n).length :=
      tally_upper _ _
    rw [List.length_finRange] at lim
    omega
  · let X := fun x : Fin n => x.val % 2 = 1
    have clear : ∀ x, X x → x.val ≠ 0 := by unfold X; intros; omega
    refine ⟨X,?_,clear,line_matching positive clear,(parity_counts n).1⟩
    intro x y xx yy edge
    change x.val + 1 = y.val ∨ y.val + 1 = x.val at edge
    unfold X at xx yy
    omega

theorem line_space : Space (line n positive) (n/2) ↔ n%2 = 1 := by
  constructor
  · intro flag
    have upper := (length_bound (line n positive) (line_cap positive)).2
    rw [ite_eq_left flag] at upper
    change 2 * (n/2) + 1 ≤ (List.finRange n).length at upper
    rw [List.length_finRange] at upper
    omega
  · intro odd
    cases n with
    | zero => omega
    | succ k =>
      let X := fun x : Fin (k+1) => x.val ≠ 0 ∧ x.val % 2 = 0
      have clear : ∀ x, X x → x.val ≠ 0 := fun _ h => h.1
      refine ⟨X,?_,clear,line_matching positive clear,?_,⟨0,positive⟩,rfl,?_⟩
      · intro x y xx yy edge
        change x.val + 1 = y.val ∨ y.val + 1 = x.val at edge
        unfold X at xx yy
        omega
      · change tally X (List.finRange (k+1)) = (k+1)/2
        rw [List.finRange_succ,tally,tally_map]
        have eq : (fun x : Fin k => X x.succ) = (fun x : Fin k => x.val % 2 = 1) := by
          funext x
          apply propext
          simp only [X,Fin.val_succ]
          omega
        rw [eq,(parity_counts k).1]
        have nz : ¬ X 0 := fun h => h.1 rfl
        simp [nz]
        omega
      · intro x xx edge
        change x.val + 1 = 0 ∨ 1 = x.val at edge
        unfold X at xx
        omega

#print axioms tally_map
#print axioms parity_counts
#print axioms line_matching
#print axioms line_cap
#print axioms line_space
end Cactus.Concrete

namespace Cactus.Concrete
open Cactus.Replay
open Classical
variable {V : Type} (H : Side V) {A : Nat}

/-- The exact length of the replacement, measured in vertices. -/
noncomputable def extent (A : Nat) : Nat := 2*A + (if Space H A then 1 else 0)

noncomputable def replacement (h : MaxClear H A) : Side (Fin (extent H A)) :=
  line (extent H A) (length_bound H h).1

theorem extent_half (A : Nat) : extent H A / 2 = A := by
  unfold extent
  split <;> omega

theorem replacement_cap (h : MaxClear H A) : MaxClear (replacement H h) A := by
  have t := line_cap (n := extent H A) (length_bound H h).1
  rw [extent_half] at t
  exact t

theorem replacement_same (h : MaxClear H A) :
    Space H A ↔ Space (replacement H h) A := by
  have t := line_space (n := extent H A) (length_bound H h).1
  rw [extent_half] at t
  refine Iff.trans ?_ t.symm
  unfold extent
  split
  · rename_i yes
    exact ⟨fun _ => by omega,fun _ => yes⟩
  · rename_i no
    exact ⟨fun h => False.elim (no h),fun eq => by omega⟩

/-- For the actual path of length 2A+f, the interface identities are
proved here. Connectivity and coverage for matched sets in trees are
the two graph-theoretic hypotheses, in addition to the value A. -/
theorem replacement_replay (opt : MaxClear H A)
    (h : TreeFacts H) (g : TreeFacts (replacement H opt))
    {R : Exterior} {E : R.State → R.State → Prop}
    {s t u : Pos (branch H) R} {a b : Pos (branch (replacement H opt)) R}
    (hs : Anchor E s) (ht : Anchor E t)
    (w : Walk (Move E) s u) (v : Walk (Move E) u t)
    (fa : Fits s a) (fb : Fits t b) :
    ∃ c : Pos (branch (replacement H opt)) R,
      c.outside = u.outside ∧ (u.onPort = false → c.onPort = false) ∧
      Walk (Move E) a c ∧ Walk (Move E) c b :=
  concrete_replay H _ h g opt (replacement_cap H opt) (replacement_same H opt)
    hs ht w v fa fb

/-- Ordinary independence bound on a path, including the empty path. -/
theorem path_limit (n : Nat) (X : Fin n → Prop)
    (ix : ∀ a b, X a → X b → a.val+1 ≠ b.val) :
    tally X (List.finRange n) ≤ (n+1)/2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [tally]
    | 1 =>
      have h := tally_upper X (List.finRange 1)
      simpa using h
    | k+2 =>
      let Y := fun x : Fin k => X x.succ.succ
      have iy : ∀ a b, Y a → Y b → a.val + 1 ≠ b.val := by
        intro a b ya yb
        have h := ix a.succ.succ b.succ.succ ya yb
        simp only [Fin.val_succ] at h
        omega
      have l := ih k (by omega) Y iy
      rw [List.finRange_succ,tally,tally_map,List.finRange_succ,tally,tally_map]
      have forbid : X 0 → X (Fin.succ 0) → False :=
        fun s t => ix _ _ s t rfl
      unfold Y at l
      split <;> split
      · exact False.elim (forbid (by assumption) (by assumption))
      all_goals omega

/-- Non-crossing case. At the top count A+1, a vacant port forces
the first vertex of the branch to be occupied. -/
theorem no_room {X : Fin (2*A+1) → Prop}
    (ix : ∀ a b, X a → X b → a.val+1 ≠ b.val)
    (full : tally X (List.finRange (2*A+1)) = A+1) : X 0 := by
  apply Classical.byContradiction
  intro nx
  have i : ∀ a b : Fin (2*A), X a.succ → X b.succ → a.val+1 ≠ b.val := by
    intro a b xa xb
    have h := ix a.succ b.succ xa xb
    simp only [Fin.val_succ] at h
    omega
  have l := path_limit (2*A) (fun x => X x.succ) i
  rw [List.finRange_succ,tally,tally_map,ite_eq_right nx] at full
  omega

#print axioms extent_half
#print axioms replacement_cap
#print axioms replacement_same
#print axioms replacement_replay
#print axioms path_limit
#print axioms no_room
end Cactus.Concrete

/-! Packing on paths. This discharges the connectivity and support
hypotheses for the path used as replacement. -/
namespace Cactus.Concrete
open Classical
open Cactus.Replay

variable {V : Type} (H : Side V)
variable {U W : V → Prop}

theorem tally_monotone (sub : InRegion W U) (xs : List V) : tally U xs ≤ tally W xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [tally,tally]
    by_cases ua : U a
    · rw [ite_eq_left ua,ite_eq_left (sub a ua)]
      omega
    · rw [ite_eq_right ua]
      omega

theorem smaller_omits (lt : count H U < count H W) : ∃ v, W v ∧ ¬U v := by
  apply Classical.byContradiction
  intro none
  have sub : InRegion U W := by
    intro x wx
    apply Classical.byContradiction
    exact fun nx => none ⟨x,wx,nx⟩
  exact Nat.not_le.mpr lt (tally_monotone sub H.vertices)

theorem sub_count (sub : InRegion W U) (same : count H U = count H W) :
    InRegion U W := by
  intro v wv
  apply Classical.byContradiction
  intro nv
  have sub' : InRegion W (adjoin U v) := by
    rintro u (hu|h)
    · exact sub u hu
    · exact h.symm ▸ wv
  have le : count H (adjoin U v) ≤ count H W := tally_monotone sub' _
  have val : count H (adjoin U v) = count H U + 1 := tally_add H.once (H.complete _) nv
  omega

theorem grow_subset (d : Nat) (sub : InRegion W U) (lim : count H U + d ≤ count H W) :
    ∃ Z, InRegion Z U ∧ InRegion W Z ∧ count H Z = count H U + d := by
  induction d generalizing U with
  | zero => exact ⟨U,fun _ h => h,sub,rfl⟩
  | succ d ih =>
    obtain ⟨x,wx,nx⟩ := smaller_omits H (U := U) (W := W) (by omega)
    have sub' : InRegion W (adjoin U x) := by
      rintro u (hu|h)
      · exact sub u hu
      · exact h.symm ▸ wx
    have val : count H (adjoin U x) = count H U + 1 := tally_add H.once (H.complete _) nx
    obtain ⟨Z,h,k,m⟩ := ih sub' (by omega)
    exact ⟨Z,fun u hu => h u (.inl hu),k,by omega⟩

variable {n : Nat} {X Y : Fin n → Prop}

noncomputable def potential (X : Fin n → Prop) : List (Fin n) → Nat
  | [] => 0
  | a :: xs => (if X a then a.val else 0) + potential X xs

theorem potential_congr {L : List (Fin n)}
    (h : ∀ x, x ∈ L → (X x ↔ Y x)) : potential X L = potential Y L := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    rw [potential,potential,h a (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem potential_add {v : Fin n} {L : List (Fin n)}
    (nd : L.Nodup) (found : v ∈ L) (absent : ¬ X v) :
    potential (adjoin X v) L = potential X L + v.val := by
  induction L with
  | nil => simp at found
  | cons a xs ih =>
    obtain ⟨avoid,distinct⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp found with rfl|inside
    · have eq : potential (adjoin X v) xs = potential X xs := by
        apply potential_congr
        intro x hx
        have ne : x ≠ v := fun h => avoid (h ▸ hx)
        simp [adjoin,ne]
      have present : adjoin X v v := .inr rfl
      rw [potential,potential,eq,ite_eq_left present,ite_eq_right absent]
      omega
    · have ne : a ≠ v := fun h => avoid (h.symm ▸ inside)
      have eq : adjoin X v a ↔ X a := by simp [adjoin,ne]
      rw [potential,potential,eq,ih distinct inside]
      omega

def Packed (X : Fin n → Prop) : Prop :=
  ∀ x, X x → x.val ≠ 0 → ∃ z, X z ∧ z.val + 2 = x.val

variable (positive : 0 < n)

theorem push_left (ix : Indep (line n positive).E X) (bad : ¬ Packed X) :
    ∃ Y, Step (line n positive).E X Y ∧
      potential Y (List.finRange n) < potential X (List.finRange n) := by
  unfold Packed at bad
  simp only [not_forall] at bad
  obtain ⟨x,xx,hx,missing⟩ := bad
  let y : Fin n := ⟨x.val-1,by omega⟩
  have dist : y.val + 1 = x.val := by change x.val-1+1 = x.val; omega
  have ne : x ≠ y := by omega
  have edge : (line n positive).E x y := .inr dist
  have ny : ¬ X y := fun xy => ix x y xx xy edge
  let D := fun z => X z ∧ z ≠ x
  have before : adjoin D x = X := by
    funext z
    by_cases h : z = x
    · subst z
      simp [adjoin,xx]
    · simp [adjoin,D,h]
  have clear : ∀ z, D z → ¬ (line n positive).E z y := by
    intro z dz e
    change z.val + 1 = y.val ∨ y.val + 1 = z.val at e
    have zx := dz.2
    exact missing ⟨z,dz.1,by omega⟩
  have iy : Indep (line n positive).E (adjoin D y) := by
    rintro a b (da|rfl) (db|rfl)
    · exact ix a b da.1 db.1
    · exact clear a da
    · exact fun e => clear b db ((line n positive).sym _ _ e)
    · exact (line n positive).irr _
  refine ⟨_,⟨ix,iy,x,y,edge,xx,ny,.inr rfl,?_,?_⟩,?_⟩
  · exact fun h => h.elim (fun d => d.2 rfl) ne
  · intro z zx zy
    simp [adjoin,D,zx,zy]
  · have one := potential_add (X := D) (List.nodup_finRange n)
          (List.mem_finRange x) (fun d => d.2 rfl)
    have two := potential_add (X := D) (List.nodup_finRange n)
          (List.mem_finRange y) (fun d => ny d.1)
    rw [before] at one
    omega

theorem pack_left (k : Nat) (bound : potential X (List.finRange n) ≤ k)
    (ix : Indep (line n positive).E X) :
    ∃ Y, Path (line n positive).E X Y ∧ Packed Y := by
  induction k generalizing X with
  | zero =>
    by_cases h : Packed X
    · exact ⟨X,.refl,h⟩
    obtain ⟨Y,_,lt⟩ := push_left positive ix h
    omega
  | succ k ih =>
    by_cases h : Packed X
    · exact ⟨X,.refl,h⟩
    obtain ⟨Y,e,lt⟩ := push_left positive ix h
    obtain ⟨Z,p,hz⟩ := ih (X := Y) (by omega) e.2.1
    exact ⟨Z,path_trans _ (.next .refl e) p,hz⟩

theorem packed_down (h : Packed X) (k : Nat) (x : Fin n) (le : x.val ≤ k) (xx : X x) :
    x.val % 2 = 0 ∧ ∀ y, y.val ≤ x.val → y.val % 2 = 0 → X y := by
  induction k generalizing x with
  | zero =>
    refine ⟨by omega,?_⟩
    intro y hy _
    have eq : y = x := Fin.ext (by omega)
    exact eq.symm ▸ xx
  | succ k ih =>
    by_cases z : x.val = 0
    · refine ⟨by omega,?_⟩
      intro y hy _
      have eq : y = x := Fin.ext (by omega)
      exact eq.symm ▸ xx
    obtain ⟨u,xu,eq⟩ := h x xx z
    obtain ⟨ev,down⟩ := ih u (by omega) xu
    refine ⟨by omega,?_⟩
    intro y hy e
    by_cases same : y = x
    · exact same.symm ▸ xx
    exact down y (by omega) e

theorem packed_inclusion (h : Packed X) (g : Packed Y)
    (same : count (line n positive) X = count (line n positive) Y) : InRegion Y X := by
  intro x xx
  apply Classical.byContradiction
  intro ny
  obtain ⟨ev,down⟩ := packed_down h x.val x (Nat.le_refl _) xx
  have sub : InRegion X Y := by
    intro y yy
    obtain ⟨ey,dy⟩ := packed_down g y.val y (Nat.le_refl _) yy
    by_cases less : y.val ≤ x.val
    · exact down y less ey
    · exact False.elim (ny (dy x (by omega) ev))
  exact ny (sub_count (line n positive) sub same.symm x xx)

theorem line_group (ix : Indep (line n positive).E X) (iy : Indep (line n positive).E Y)
    (same : count (line n positive) X = count (line n positive) Y) :
    Path (line n positive).E X Y := by
  obtain ⟨U,p,h⟩ := pack_left positive _ (Nat.le_refl _) ix
  obtain ⟨W,q,g⟩ := pack_left positive _ (Nat.le_refl _) iy
  have eq := (path_count (line n positive) p).symm.trans
               (same.trans (path_count (line n positive) q))
  have agree : U = W := by
    funext x
    exact propext ⟨packed_inclusion positive h g eq x,packed_inclusion positive g h eq.symm x⟩
  rw [agree] at p
  exact path_trans _ p (path_symm _ (line n positive).sym q)
end Cactus.Concrete

namespace Cactus.Concrete
open Classical
open Cactus.Replay

variable {n : Nat} (positive : 0 < n)

theorem line_visits {X : Fin n → Prop} (ix : Indep (line n positive).E X)
    (size : 0 < count (line n positive) X)
    (lim : 2 * count (line n positive) X ≤ n) (v : Fin n) :
    Support (line n positive).E X v := by
  let W := fun x : Fin n => x.val % 2 = v.val % 2
  have large : n/2 ≤ count (line n positive) W := by
    change n/2 ≤ tally W (List.finRange n)
    by_cases zero : v.val % 2 = 0
    · unfold W
      rw [zero,(parity_counts n).2]
      omega
    · have one : v.val % 2 = 1 := by omega
      unfold W
      rw [one,(parity_counts n).1]
      exact Nat.le_refl _
  let empty := fun _ : Fin n => False
  have unoccupied (xs : List (Fin n)) : tally empty xs = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [tally,ih,empty]
  have single : count (line n positive) (adjoin empty v) = 1 := by
    unfold count
    rw [tally_add (line n positive).once ((line n positive).complete v) (by exact id)]
    rw [unoccupied]
  have sub : InRegion W (adjoin empty v) := by
    rintro u (absurd|eq)
    · exact False.elim absurd
    · subst u
      rfl
  obtain ⟨Y,holds,color,sz⟩ :=
    grow_subset (line n positive) (count (line n positive) X - 1) sub (by omega)
  have iy : Indep (line n positive).E Y := by
    intro x y xx yy edge
    have ex := color _ xx
    have ey := color _ yy
    unfold W at ex ey
    change x.val + 1 = y.val ∨ y.val + 1 = x.val at edge
    omega
  exact ⟨Y,line_group positive ix iy (by omega),holds v (.inr rfl)⟩

theorem line_facts : TreeFacts (line n positive) := by
  constructor
  · rintro X ix ⟨f,adj,inj⟩ size v
    have eq := endpoints_count_aux (line n positive) _ (Nat.le_refl _) ix f adj inj
    have lim : count (line n positive) (endpoints X f) ≤ (List.finRange n).length :=
      tally_upper _ _
    rw [List.length_finRange] at lim
    exact line_visits positive ix size (by omega) v
  · exact fun _ _ ix iy _ _ => line_group positive ix iy

variable {V : Type} (H : Side V) {A : Nat}

/-- Replay to the path with no supplied assumptions on that path. -/
theorem to_line (opt : MaxClear H A) (h : TreeFacts H)
    {R : Exterior} {E : R.State → R.State → Prop}
    {s t u : Pos (branch H) R} {a b : Pos (branch (replacement H opt)) R}
    (hs : Anchor E s) (ht : Anchor E t)
    (w : Walk (Move E) s u) (v : Walk (Move E) u t)
    (fa : Fits s a) (fb : Fits t b) :
    ∃ c : Pos (branch (replacement H opt)) R,
      c.outside = u.outside ∧ (u.onPort = false → c.onPort = false) ∧
      Walk (Move E) a c ∧ Walk (Move E) c b :=
  replacement_replay H opt h (line_facts (length_bound H opt).1) hs ht w v fa fb

/-- Replay back from the same replacement with the same hypotheses. -/
theorem from_line (opt : MaxClear H A) (h : TreeFacts H)
    {R : Exterior} {E : R.State → R.State → Prop}
    {s t u : Pos (branch (replacement H opt)) R} {a b : Pos (branch H) R}
    (hs : Anchor E s) (ht : Anchor E t)
    (w : Walk (Move E) s u) (v : Walk (Move E) u t)
    (fa : Fits s a) (fb : Fits t b) :
    ∃ c : Pos (branch H) R,
      c.outside = u.outside ∧ (u.onPort = false → c.onPort = false) ∧
      Walk (Move E) a c ∧ Walk (Move E) c b :=
  concrete_replay (replacement H opt) H (line_facts (length_bound H opt).1) h
    (replacement_cap H opt) opt (replacement_same H opt).symm hs ht w v fa fb

#print axioms tally_monotone
#print axioms smaller_omits
#print axioms sub_count
#print axioms grow_subset
#print axioms potential_congr
#print axioms potential_add
#print axioms push_left
#print axioms pack_left
#print axioms packed_down
#print axioms packed_inclusion
#print axioms line_group
#print axioms line_visits
#print axioms line_facts
#print axioms to_line
#print axioms from_line
end Cactus.Concrete

namespace Cactus.Replay

variable {P Q : Branch} {R : Exterior} {A : Nat} {F : Prop}
variable {s t : Pos P R} {a b : Pos Q R}
variable {E : R.State → R.State → Prop}

/-- An observation prescribes any exterior test and optionally demands
the vacancy of p. -/
def Seen (E : R.State → R.State → Prop) (s : Pos P R)
    (test : R.State → Prop) (vacant : Prop) : Prop :=
  ∃ u, Walk (Move E) s u ∧ test u.outside ∧ (vacant → u.onPort = false)

theorem fit_anchor (h : Anchor E s) (f : Fits s a) : Anchor E a := by
  obtain ⟨_,m⟩ := h
  obtain ⟨b,e,_⟩ := lift_cross m f
  exact ⟨b,e⟩

theorem fit_back (h : Anchor E s) (f : Fits s a) : Fits a s :=
  ⟨anchor_ready h,f.2.1.symm,f.2.2.1.symm,f.2.2.2.symm⟩

theorem seen_transfer (h : Profile P A F) (g : Profile Q A F)
    (cq : Connected Q) (hs : Anchor E s) (fa : Fits s a)
    {test : R.State → Prop} {vacant : Prop} (obs : Seen E s test vacant) :
    Seen E a test vacant := by
  obtain ⟨u,p,yes,off⟩ := obs
  obtain ⟨c,eq,o,w,_⟩ :=
    crossing_replay h g cq hs hs p (p.reverse move_sym) fa fa
  exact ⟨c,w,eq.symm ▸ yes,fun v => o (off v)⟩

theorem same_observations (h : Profile P A F) (g : Profile Q A F)
    (cp : Connected P) (cq : Connected Q) (hs : Anchor E s) (fa : Fits s a)
    (test : R.State → Prop) (vacant : Prop) :
    Seen E s test vacant ↔ Seen E a test vacant :=
  ⟨seen_transfer h g cq hs fa,
    seen_transfer g h cp (fit_anchor hs fa) (fit_back hs fa)⟩

theorem transfer (h : Profile P A F) (g : Profile Q A F)
    (cq : Connected Q) (hs : Anchor E s) (ht : Anchor E t)
    (fa : Fits s a) (fb : Fits t b) (p : Walk (Move E) s t) :
    Walk (Move E) a b := by
  obtain ⟨_,_,_,w,v⟩ := crossing_replay h g cq hs ht p .refl fa fb
  exact w.trans v

/-- Connectivity of crossing records agrees in both directions. -/
theorem anchored_iff (h : Profile P A F) (g : Profile Q A F)
    (cp : Connected P) (cq : Connected Q) (hs : Anchor E s) (ht : Anchor E t)
    (fa : Fits s a) (fb : Fits t b) :
    Walk (Move E) s t ↔ Walk (Move E) a b :=
  ⟨transfer h g cq hs ht fa fb,transfer g h cp (fit_anchor hs fa) (fit_anchor ht fb)
    (fit_back hs fa) (fit_back ht fb)⟩

theorem two_sides (hs : Anchor E s) :
    ∃ x y, R.Free x ∧ Walk (Move E) s ⟨true,s.branch,x⟩ ∧
                        Walk (Move E) s ⟨false,s.branch,y⟩ := by
  obtain ⟨⟨t,b,y⟩,m⟩ := hs
  obtain ⟨o,d,x⟩ := s
  have eq : d = b := m.2.2.1
  subst b
  have w : Walk (Move E) ⟨o,d,x⟩ ⟨t,d,y⟩ := .next .refl (.inr m)
  rcases m.2.2.2 with ⟨on,off,_⟩|⟨off,on,_⟩
  · change o = true at on
    change t = false at off
    subst o
    subst t
    exact ⟨x,y,m.1.2 rfl,.refl,w⟩
  · change o = false at off
    change t = true at on
    subst o
    subst t
    exact ⟨y,x,m.2.1.2 rfl,w,.refl⟩

#print axioms fit_anchor
#print axioms fit_back
#print axioms seen_transfer
#print axioms same_observations
#print axioms transfer
#print axioms anchored_iff
#print axioms two_sides
end Cactus.Replay

namespace Cactus.Concrete
open Classical
open Cactus.Replay
variable {n : Nat} (positive : 0 < n)
variable {R : Exterior} {E : R.State → R.State → Prop}

theorem one_on_line {X : Fin n → Prop} (ix : Indep (line n positive).E X)
    (one : count (line n positive) X = 1) (v : Fin n) :
    Support (line n positive).E X v := by
  by_cases big : 2 ≤ n
  · exact line_visits positive ix (by omega) (by omega) v
  obtain ⟨a,xa⟩ := tally_pos (X := X) (L := (line n positive).vertices)
          (show 0 < count (line n positive) X from by omega)
  have eq : a = v := Fin.ext (by omega)
  exact ⟨X,.refl,eq ▸ xa⟩

/-- An empty branch at a crossing is entered from the occupied side.
For a positive branch count one explores from the vacant side. -/
theorem line_seen {s : Pos (branch (line n positive)) R}
    (hs : Anchor E s) (v : Fin n) :
    ∃ u, Walk (Move E) s u ∧ u.branch.val v := by
  let T := line n positive
  have ok := (anchor_ready hs).1
  obtain ⟨x,y,free,on,off⟩ := two_sides hs
  have finish : ∀ (Z : Placement T) r,
      Walk (Move E) s ⟨false,Z,r⟩ → Support T.E Z.val v →
      ∃ u, Walk (Move E) s u ∧ u.branch.val v := by
    rintro Z r w ⟨J,p,jv⟩
    have ij : Indep T.E J := by
      cases p with
      | refl => exact Z.property
      | next _ e => exact e.2.1
    have l := to_walk T p Z.property ij
    exact ⟨_,w.trans (promote E (inside_off r l)),jv⟩
  by_cases pos : 0 < count T s.branch.val
  · exact finish s.branch y off
      ((line_facts positive).visits _ s.branch.property ok.2 pos v)
  have zero : count T s.branch.val = 0 := by omega
  have empty : ∀ u, ¬s.branch.val u := by
    intro u
    let D := fun _ : Fin n => False
    have none (xs : List (Fin n)) : tally D xs = 0 := by
      induction xs with
      | nil => rfl
      | cons a xs ih => simp [tally,ih,D]
    have sub : InRegion s.branch.val D := fun _ h => False.elim h
    exact sub_count T sub ((none T.vertices).trans zero.symm) u
  obtain ⟨b,hb⟩ := T.nonempty
  let Y := adjoin s.branch.val b
  have iy : Indep T.E Y := by
    rintro a c (ha|rfl) (hc|rfl)
    · exact False.elim (empty a ha)
    · exact False.elim (empty a ha)
    · exact False.elim (empty c hc)
    · exact T.irr _
  have ins : Put T s.branch.val Y := ⟨b,hb,empty b,rfl⟩
  have m := insert_count T ins
  have one : count T Y = 1 := by omega
  have w : Walk (Move E) s ⟨false,(⟨Y,iy⟩ : Placement T),x⟩ :=
    .next on (.inl (.park ins ok.1 free))
  exact finish ⟨Y,iy⟩ x w (one_on_line positive iy one v)
#print axioms one_on_line
#print axioms line_seen
end Cactus.Concrete

/-! Removing the matching restriction on crossings. All branch
placements are independent by definition. A raw crossing tests
clearance but makes no matching test. -/
namespace Cactus.Concrete
open Cactus.Replay
open Classical

variable {V : Type} (H : Side V)
variable {R : Exterior} {E : R.State → R.State → Prop}
variable {s t : Pos (branch H) R}

def RawEndpoint (s : Pos (branch H) R) : Prop :=
  Clear H s.branch.val ∧ (s.onPort = true → R.Free s.outside)

def RawCross (E : R.State → R.State → Prop)
    (s t : Pos (branch H) R) : Prop :=
  RawEndpoint H s ∧ RawEndpoint H t ∧ s.branch = t.branch ∧
  ((s.onPort = true ∧ t.onPort = false ∧ E s.outside t.outside) ∨
   (s.onPort = false ∧ t.onPort = true ∧ E t.outside s.outside))

def RawMove (E : R.State → R.State → Prop)
    (s t : Pos (branch H) R) : Prop :=
  Link (branch H) R s t ∨ RawCross H E s t

def RawAnchor (E : R.State → R.State → Prop) (s : Pos (branch H) R) : Prop :=
  ∃ t, RawCross H E s t

def BranchFull (E : R.State → R.State → Prop) (s : Pos (branch H) R) : Prop :=
  ∀ x, ∃ t, Walk (RawMove H E) s t ∧ t.branch.val x

def RawSeen (E : R.State → R.State → Prop) (s : Pos (branch H) R)
    (test : R.State → Prop) (vacant : Prop) : Prop :=
  ∃ u, Walk (RawMove H E) s u ∧ test u.outside ∧ (vacant → u.onPort = false)

/-- Only non-boundary vertices need to have a neighbor. This covers
a one-vertex path attached to p at its only vertex. -/
def Interior (H : Side V) : Prop := ∀ x, ¬H.boundary x → ∃ y, H.E x y

theorem raw_cross_sym (m : RawCross H E s t) : RawCross H E t s := by
  obtain ⟨hs,ht,c,⟨x,y,e⟩|⟨x,y,e⟩⟩ := m
  · exact ⟨ht,hs,c.symm,.inr ⟨y,x,e⟩⟩
  · exact ⟨ht,hs,c.symm,.inl ⟨y,x,e⟩⟩

theorem raw_sym (s t : Pos (branch H) R) (m : RawMove H E s t) : RawMove H E t s :=
  m.elim (fun l => .inl (link_sym s t l)) (fun e => .inr (raw_cross_sym H e))

theorem propagate (full : BranchFull H E s) (w : Walk (RawMove H E) s t) :
    BranchFull H E t := by
  intro x
  obtain ⟨u,p,ux⟩ := full x
  exact ⟨u,(w.reverse (raw_sym H)).trans p,ux⟩

theorem erase_filter (p : Walk (Move E) s t) : Walk (RawMove H E) s t := by
  induction p with
  | refl => exact .refl
  | next _ step ih =>
    refine .next ih ?_
    rcases step with l|⟨a,b,c,o⟩
    · exact .inl l
    · exact .inr ⟨⟨a.1.1,a.2⟩,⟨b.1.1,b.2⟩,c,o⟩

theorem erase_anchor (a : Anchor E s) : RawAnchor H E s := by
  obtain ⟨u,h,k,c,o⟩ := a
  exact ⟨u,⟨h.1.1,h.2⟩,⟨k.1.1,k.2⟩,c,o⟩

theorem blocked_branch {D : V → Prop} (locked : Blocked H.E D) (clear : Clear H D)
    (sub : InRegion s.branch.val D) (p : Walk (RawMove H E) s t) :
    InRegion t.branch.val D := by
  induction p with
  | refl => exact sub
  | @next u w _ step ih =>
    rcases step with l|e
    · cases l with
      | outer => exact ih
      | inner move _ => exact fixed locked ih (.next .refl move)
      | @park b c x put _ _ =>
        obtain ⟨a,_,_,eq⟩ := put
        change c.val = adjoin b.val a at eq
        intro z dz
        change c.val z
        rw [eq]
        exact .inl (ih z dz)
      | @take b c x put _ _ =>
        obtain ⟨a,ba,_,eq⟩ := put
        change c.val = adjoin b.val a at eq
        intro z dz
        have zh : c.val z := ih z dz
        rw [eq] at zh
        exact zh.elim id (fun e => False.elim (clear z dz (e.symm ▸ ba)))
    · rw [← e.2.2.1]
      exact ih

theorem full_endpoint (inside : Interior H) (full : BranchFull H E s)
    (on : RawEndpoint H s) : Endpoint s := by
  refine ⟨⟨on.1,?_⟩,on.2⟩
  change Paired H s.branch.val
  apply Classical.byContradiction
  intro unpaired
  obtain ⟨D,sub,⟨x,dx⟩,locked⟩ := obstruct H unpaired
  have clear : Clear H D := fun z dz => on.1 z (sub z dz)
  obtain ⟨y,e⟩ := inside x (clear x dx)
  obtain ⟨u,p,uy⟩ := full y
  exact u.branch.property x y (blocked_branch H locked clear sub p x dx) uy e

theorem full_cross (inside : Interior H) (full : BranchFull H E s)
    (cross : RawCross H E s t) : Cross E s t :=
  ⟨full_endpoint H inside full cross.1,
   full_endpoint H inside (propagate H full (.next .refl (.inr cross))) cross.2.1,cross.2.2⟩

theorem full_anchor (inside : Interior H) (full : BranchFull H E s)
    (a : RawAnchor H E s) : Anchor E s := by
  obtain ⟨t,c⟩ := a
  exact ⟨t,full_cross H inside full c⟩

theorem raw_iff (inside : Interior H) (full : BranchFull H E s) :
    Walk (RawMove H E) s t ↔ Walk (Move E) s t := by
  refine ⟨?_,erase_filter H⟩
  intro w
  induction w with
  | refl => exact .refl
  | next p step ih =>
    exact .next ih (step.elim Or.inl (fun c =>
      .inr (full_cross H inside (propagate H full p) c)))

theorem observed_iff (inside : Interior H) (full : BranchFull H E s)
    (test : R.State → Prop) (vacant : Prop) :
    RawSeen H E s test vacant ↔ Seen E s test vacant := by
  constructor
  · rintro ⟨u,p,h⟩
    exact ⟨u,(raw_iff H inside full).mp p,h⟩
  · rintro ⟨u,p,h⟩
    exact ⟨u,erase_filter H p,h⟩

theorem line_interior {n : Nat} (positive : 0 < n) :
    Interior (line n positive) := by
  intro x h
  change ¬x.val = 0 at h
  refine ⟨⟨x.val-1,by omega⟩,.inr ?_⟩
  change x.val-1+1 = x.val
  omega

#print axioms raw_cross_sym
#print axioms raw_sym
#print axioms propagate
#print axioms erase_filter
#print axioms erase_anchor
#print axioms blocked_branch
#print axioms full_endpoint
#print axioms full_cross
#print axioms full_anchor
#print axioms raw_iff
#print axioms observed_iff
#print axioms line_interior
end Cactus.Concrete

namespace Cactus.Concrete
open Cactus.Replay

variable {V : Type} (H : Side V) {A : Nat}
variable {R : Exterior} {E : R.State → R.State → Prop}
variable {s : Pos (branch H) R}

/-- The crossing substitution in the branch/exterior model. Given the
two tree facts and a matching optimum on the removed branch, every
crossing with full branch support has a representative in the new
graph. It has full branch support, preserves every exterior observation
with optional port vacancy, and reflects as well as preserves connection
to any other represented crossing with full branch support.
There is no matching restriction on RawMove. The exterior graph and
the meaning of its crossing pairs are left as parameters. -/
theorem crossing_substitution (inside : Interior H) (trees : TreeFacts H)
    (opt : MaxClear H A) (full : BranchFull H E s) (a : RawAnchor H E s) :
    ∃ z : Pos (branch (replacement H opt)) R,
      Fits s z ∧ RawAnchor (replacement H opt) E z ∧
      BranchFull (replacement H opt) E z ∧
      (∀ test vacant, RawSeen H E s test vacant ↔
                      RawSeen (replacement H opt) E z test vacant) ∧
      ∀ t : Pos (branch H) R, BranchFull H E t → RawAnchor H E t →
      ∀ w : Pos (branch (replacement H opt)) R, Fits t w →
        (Walk (RawMove H E) s t ↔ Walk (RawMove (replacement H opt) E) z w) := by
  let T := replacement H opt
  have g : TreeFacts T := line_facts (length_bound H opt).1
  have interior : Interior T := line_interior (length_bound H opt).1
  have p := profile H trees opt
  have q : Profile (branch T) A (Space H A) := by
    rw [propext (replacement_same H opt)]
    exact profile T g (replacement_cap H opt)
  have anchor := full_anchor H inside full a
  obtain ⟨z,f⟩ := representative p q (anchor_ready anchor)
  have other := fit_anchor anchor f
  have visited : BranchFull T E z := by
    intro x
    obtain ⟨u,w,ux⟩ := line_seen (length_bound H opt).1 other x
    exact ⟨u,erase_filter T w,ux⟩
  refine ⟨z,f,erase_anchor T other,visited,?_,?_⟩
  · intro test vacant
    exact (observed_iff H inside full test vacant).trans
      ((same_observations p q (connected H trees) (connected T g) anchor f test vacant).trans
        (observed_iff T interior visited test vacant).symm)
  · intro t live h w fw
    have target := full_anchor H inside live h
    exact (raw_iff H inside full).trans
      ((anchored_iff p q (connected H trees) (connected T g) anchor target f fw).trans
        (raw_iff T interior visited).symm)

#print axioms crossing_substitution
end Cactus.Concrete

namespace Cactus.Concrete
open Cactus.Replay

variable {V W : Type} (H : Side V) (K : Side W)
variable {R : Exterior} {E : R.State → R.State → Prop}
variable {s : Pos (branch H) R} {z : Pos (branch K) R}

def NoCross (E : R.State → R.State → Prop) (s : Pos (branch H) R) : Prop :=
  ∀ t, Walk (Link (branch H) R) s t → ¬ RawAnchor H E t

theorem internal_only {t : Pos (branch H) R} (none : NoCross H E s)
    (w : Walk (RawMove H E) s t) : Walk (Link (branch H) R) s t := by
  induction w with
  | refl => exact .refl
  | next _ step ih =>
    rcases step with e|e
    · exact .next ih e
    · exact False.elim (none _ ih ⟨_,e⟩)

theorem no_cross_seen {u : Pos (branch H) R} (none : NoCross H E s)
    (can : Walk (Link (branch H) R) s u) (off : u.onPort = false)
    (test : R.State → Prop) (vacant : Prop) :
    RawSeen H E s test vacant ↔ ∃ r, Walk R.slide s.outside r ∧ test r := by
  constructor
  · rintro ⟨t,w,h,_⟩
    exact ⟨_,project (internal_only H none w),h⟩
  · rintro ⟨r,w,h⟩
    have q : Walk (Link (branch H) R) u (pair (restrict u) r) :=
      lift_outer (q := restrict u) ((project can).reverse R.sym |>.trans w) off
    exact ⟨_,erase_filter H (promote E (can.trans q)),h,fun _ => off⟩

/-- Absence of departures from p transfers using the original product
class, and absence of arrivals into p follows from the path bound. -/
theorem no_cross_transfer {u : Pos (branch H) R} (none : NoCross H E s)
    (sheet : RawEndpoint H s) (on : s.onPort = true)
    (can : Walk (Link (branch H) R) s u) (off : u.onPort = false)
    (same : z.outside = s.outside)
    (blocked : ∀ t, Walk (Link (branch K) R) z t → t.onPort = false →
                     ¬Clear K t.branch.val) :
    NoCross K E z := by
  rintro t w ⟨b,ht,_,_,cases⟩
  rcases cases with ⟨_,_,e⟩|⟨o,_,_⟩
  · have outer := project w
    rw [same] at outer
    have port : t.onPort = true := by
      by_cases yes : t.onPort = true
      · exact yes
      · exact False.elim (blocked t w (Bool.eq_false_iff.mpr yes) ht.1)
    have free := ht.2 port
    have path : Walk (Link (branch H) R) s (pair (restrict s) t.outside) :=
      join_pair (sheet.2 on) (project_inner can) off .refl outer (fun _ => free)
    apply none _ path
    refine ⟨⟨false,s.branch,b.outside⟩,⟨sheet.1,fun _ => free⟩,
      ⟨sheet.1,?_⟩,rfl,.inl ⟨on,rfl,e⟩⟩
    intro bad
    contradiction
  · exact blocked t w o ht.1

theorem no_cross_equiv {u : Pos (branch H) R} {b : Pos (branch K) R}
    (none : NoCross H E s) (sheet : RawEndpoint H s) (on : s.onPort = true)
    (can : Walk (Link (branch H) R) s u) (off : u.onPort = false)
    (same : z.outside = s.outside)
    (blocked : ∀ t, Walk (Link (branch K) R) z t → t.onPort = false →
                     ¬Clear K t.branch.val)
    (can' : Walk (Link (branch K) R) z b) (off' : b.onPort = false) :
    NoCross K E z ∧ ∀ test vacant, RawSeen H E s test vacant ↔ RawSeen K E z test vacant := by
  have nc := no_cross_transfer H K none sheet on can off same blocked
  refine ⟨nc,?_⟩
  intro test vacant
  rw [no_cross_seen H none can off,no_cross_seen K nc can' off',same]

theorem path_off_blocked {A : Nat} (positive : 0 < 2*A+1)
    {r t : Pos (branch (line (2*A+1) positive)) R}
    (size : Weight r = A+1) (w : Walk (Link (branch (line (2*A+1) positive)) R) r t)
    (off : t.onPort = false) : ¬ Clear (line (2*A+1) positive) t.branch.val := by
  have eq := (weight w).symm.trans size
  unfold Weight at eq
  rw [off] at eq
  change tally t.branch.val (List.finRange (2*A+1)) + 0 = A+1 at eq
  have first := no_room (X := t.branch.val)
    (fun a b xa xb e => t.branch.property a b xa xb (.inl e)) eq
  exact fun clear => clear 0 first rfl

#print axioms internal_only
#print axioms no_cross_seen
#print axioms no_cross_transfer
#print axioms no_cross_equiv
#print axioms path_off_blocked
end Cactus.Concrete

namespace Cactus.Concrete
open Cactus.Replay
variable {V : Type} (H : Side V)
variable {R : Exterior} {E : R.State → R.State → Prop}
variable {s u : Pos (branch H) R}

/-- The non-crossing case at the top level, including existence of
the corresponding class on the odd replacement path. In order to
obtain fullness in the paper one additionally uses path packing
on the entire path, including the port. -/
theorem top_substitution {A : Nat} (positive : 0 < 2*A+1)
    (none : NoCross H E s) (sheet : RawEndpoint H s) (on : s.onPort = true)
    (can : Walk (Link (branch H) R) s u) (off : u.onPort = false)
    (top : Weight s = A+1) :
    ∃ z : Pos (branch (line (2*A+1) positive)) R,
      z.onPort = true ∧ z.outside = s.outside ∧ Weight z = Weight s ∧
      NoCross (line (2*A+1) positive) E z ∧
      ∀ test vacant, RawSeen H E s test vacant ↔
        RawSeen (line (2*A+1) positive) E z test vacant := by
  let T := line (2*A+1) positive
  have flag := (line_space positive).mpr (by omega)
  have size := line_cap positive
  have half : (2*A+1)/2 = A := by omega
  rw [half] at size flag
  have prof := profile T (line_facts positive) size
  obtain ⟨b,c,h,n,ins⟩ := prof.top.mp flag
  let z : Pos (branch T) R := ⟨true,b,s.outside⟩
  let y : Pos (branch T) R := ⟨false,c,s.outside⟩
  have step : Walk (Link (branch T) R) z y := .next .refl (.park ins h.1 (sheet.2 on))
  have count : Weight z = A+1 := by
    change (branch T).count b + 1 = A+1
    rw [n]
  refine ⟨z,rfl,rfl,count.trans top.symm,?_⟩
  exact no_cross_equiv H T none sheet on can off rfl
    (fun _ w => path_off_blocked positive count w) step rfl

#print axioms top_substitution
end Cactus.Concrete
