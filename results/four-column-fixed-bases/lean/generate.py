"""Generate a Lean proof of every prescribed cell value for one fixed-base witness."""
from pathlib import Path
from itertools import combinations
import argparse
import json
here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--base', required=True, help='one of the fifteen types in all-bases-37.json')
parser.add_argument('--output-dir', type=Path, default=here)
args=parser.parse_args()
mate=json.loads((here/'all-bases-37.json').read_text())[args.base]['mate']
n=56
singles=[i for i,x in enumerate(mate) if x==-1]
pairs=[(p,q) for p,q in enumerate(mate) if q>p]
assert len(singles)==20 and len(pairs)==17 and mate.count(-2)==2
labels=[0]*n
for i,p in enumerate(singles,1):labels[p]=i
for i,(p,q) in enumerate(pairs,21):labels[p]=labels[q]=i
def cellcross(p,q):return (p//4*4+q%4,q//4*4+p%4)
known={}
proofs=[]
def add(p,q,reason):
    key=min(p,q),max(p,q)
    if key in known:return False
    name='h%d_%d'%key
    if p>q:reason='K.sym ('+reason+')'
    proofs.append(f'private theorem {name} : K {key[0]} {key[1]} := {reason}')
    known[key]=name
    return True
def ref(p,q):
    name=known[min(p,q),max(p,q)]
    return name if p<=q else f'(K.sym {name})'
for p in range(n):
    add(p,p,f'K.diag {p}')
    for q in range(p+1,n):
        if not labels[p] or not labels[q]:add(p,q,f'K.hole {p} {q} (by decide)')
        elif p//4==q//4 or p%4==q%4:add(p,q,f'K.line {p} {q} (by decide)')
        else:
            x,y=cellcross(p,q)
            if mate[p]==q and mate[x]==y:add(p,q,f'K.doublePair {p} {q} (by decide)')
while True:
    before=len(known)
    for p,q in combinations(range(n),2):
        if (p,q) in known:continue
        x,y=cellcross(p,q)
        if tuple(sorted((x,y))) in known:
            add(p,q,f'K.rectangle {p} {q} (by decide) {ref(x,y)}')
            continue
        for a,b in [(p,q),(q,p)]:
            s=mate[a]
            if s>=0 and s!=b and tuple(sorted((a,s))) in known and tuple(sorted((s,b))) in known:
                add(a,b,f'K.replace {a} {s} {b} (by decide) {ref(a,s)} {ref(s,b)}')
                break
    if before==len(known):break
assert len(known)==n*(n+1)//2,len(known)
header='''import Std

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
namespace Symmetric37

-- A zero denotes a hole. Positive labels record singleton or paired classes.
def labels : List Nat := LABELS
def value (p : Nat) := (labels[p]?).getD 0
def leftCorner (p q : Nat) := (p / 4) * 4 + q % 4
def selected (p q : Nat) : Bool := p != q && value p != 0 && value p == value q
-- K records a derivation of the prescribed value; a hole has zero vector.
-- All rules used below for the concrete grid are the unsigned closure rules.
inductive K : Nat → Nat → Prop
  | diag (p) : K p p
  | sym {p q} : K p q → K q p
  | hole (p q) : (value p == 0 || value q == 0) = true → K p q
  | line (p q) : (p / 4 == q / 4 || p % 4 == q % 4) = true → K p q
  | rectangle (p q) : (p / 4 != q / 4 && p % 4 != q % 4) = true →
      K (leftCorner p q) (leftCorner q p) → K p q
  | doublePair (p q) : (selected p q && selected (leftCorner p q) (leftCorner q p)
      && p / 4 != q / 4 && p % 4 != q % 4) = true → K p q
  | replace (p s q) : (selected p s && value q != value p && value q != 0) = true →
      K p s → K s q → K p q

inductive Each {α : Type} (P : α → Prop) : List α → Prop
  | nil : Each P []
  | cons {x xs} : P x → Each P xs → Each P (x :: xs)

def cells := List.range 56
def rowBase (r : Nat) := (List.range 4).filter (fun c => let v := value (4*r+c); 0 < v && v ≤ 20)
theorem base_check : (List.range 14).map rowBase = EXPECTED := by decide
theorem counts_check :
    ((List.range 20).all (fun i => labels.count (i+1) == 1) &&
     (List.range 17).all (fun i => labels.count (i+21) == 2) &&
     labels.count 0 == 2 && labels.length == 56) = true := by decide

'''.replace('LABELS',str(labels))
rows=[]
for p in range(n):
    pr='Each.nil'
    for q in reversed(range(n)):pr=f'Each.cons {ref(p,q)} ({pr})'
    rows.append(f'private theorem row_{p} : Each (K {p}) cells := {pr}')
pr='Each.nil'
for p in reversed(range(n)):pr=f'Each.cons row_{p} ({pr})'
foot='''
private theorem useAll {α : Type} {P : α → Prop} {xs : List α}
    (h : Each P xs) : ∀ x ∈ xs, P x := by
  induction h with
  | nil => simp
  | cons hx _ ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact hx
    · exact ih x h

theorem every_prescribed_value (p q : Fin 56) : K p.val q.val := by
  have hp := useAll allRows p.val (List.mem_range.mpr p.isLt)
  exact useAll hp q.val (List.mem_range.mpr q.isLt)

#print axioms every_prescribed_value
#print axioms base_check
#print axioms counts_check
end Symmetric37
'''
name='Base'+args.base
row_types=[[c for c in range(4) if mate[4*r+c]==-1] for r in range(14)]
assert row_types[:6]==[list(pair) for pair in combinations(range(4),2)]
assert row_types[6:]==[[c] for c,k in enumerate(args.base) for _ in range(int(k))]
header=header.replace('EXPECTED',str(row_types)).replace('namespace Symmetric37','namespace '+name)
foot=foot.replace('end Symmetric37','end '+name)
(args.output_dir/(name+'.lean')).write_text(header+'\n'.join(proofs+rows)+f'\nprivate theorem allRows : Each (fun p => Each (K p) cells) cells := {pr}\n'+foot)
