import EndpointGram

/-! Rational reconstruction of a three-copy slack block from the compact witnesses. Spin
labels in six-j symbols are doubled. Intermediate arrays keep the executable calculation finite. -/
namespace FiveLoss.Endpoint
open scoped ComplexOrder

structure Source where
  n : ℕ
  trace : ℚ
  detection : List (ℕ × ℕ × ℕ × ℚ)
  grams : List (ℕ × Input)

namespace Sector

def sign (k : ℕ) : ℚ := if k % 2 = 0 then 1 else -1

def allowed (a b c : ℕ) : Bool :=
  decide (a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b ∧ (a+b+c)%2 = 0)

def triangle (a b c : ℕ) : ℚ :=
  if allowed a b c then
    ((((a+b-c)/2).factorial * ((a+c-b)/2).factorial * ((b+c-a)/2).factorial : ℕ) : ℚ) /
      (((a+b+c)/2+1).factorial : ℚ)
  else 0

def racah (a b c d e f : ℕ) : ℚ :=
  if !(allowed a b c && allowed a e f && allowed d b f && allowed d e c) then 0 else
  let u := (a+b+c)/2
  let v := (a+e+f)/2
  let w := (d+b+f)/2
  let x := (d+e+c)/2
  let y := (a+b+d+e)/2
  let z := (a+c+d+f)/2
  let h := (b+c+e+f)/2
  let low := max (max u v) (max w x)
  let high := min y (min z h)
  ((List.range (high+1-low)).map fun i =>
    let k := low+i
    sign k * ((k+1).factorial : ℚ) /
      (((k-u).factorial * (k-v).factorial * (k-w).factorial * (k-x).factorial *
        (y-k).factorial * (z-k).factorial * (h-k).factorial : ℕ) : ℚ)).sum

/-- `s` is the scaled squared diagonal basis weight and `q` the positive dyadic scale. -/
def normalize : ℕ → ℚ → ℚ → ℚ × ℚ
  | 0, s, q => (s,q)
  | fuel+1, s, q => if s < 1 then normalize fuel (4*s) (2*q)
    else if 4 ≤ s then normalize fuel (s/4) (q/2) else (s,q)

structure Spins where
  lo : ℕ
  dim : ℕ
  sq : Array ℚ
  q : Array ℚ
  tri : Array ℚ

def buildSpins (n j : ℕ) : Spins :=
  let lo := (max j n - min j n)/2
  let dim := min n ((j+n)/2)+1-lo
  let tri := Array.ofFn (n := dim) fun i => triangle n j (2*(lo+i.val))
  let weights := Array.ofFn (n := dim) fun i =>
    let a := lo+i.val
    normalize (8*(n+1)) ((2*a+1 : ℕ) * triangle n n (2*a) * tri.getD i.val 0) 1
  ⟨lo, dim, weights.map Prod.fst, weights.map Prod.snd, tri⟩

abbrev Mat := Array (Array ℚ)

def atQ (a : Array ℚ) (i : ℕ) : ℚ := a.getD i 0

def mkMat (m k : ℕ) (f : ℕ → ℕ → ℚ) : Mat :=
  Array.ofFn (n := m) fun i => Array.ofFn (n := k) fun j => f i.val j.val

def readQ (M : Mat) (i j : ℕ) : ℚ := (M.getD i #[]).getD j 0

def sumQ (dim : ℕ) (f : ℕ → ℚ) : ℚ := ((List.range dim).map f).sum

def readBlock (p : Input) (i j : ℕ) : ℚ :=
  (((p.numerator.getD i #[]).getD j 0 : ℤ) : ℚ) / (p.den : ℚ)

/-- The averaged seed slack of total doubled spin `p`, in increasing positive-swap pair order. -/
def slack (src : Source) (p : ℕ) : Mat := Id.run do
  let n := src.n
  let g := buildSpins n p
  let m := g.dim
  let a := fun i => g.lo+i
  let phase := fun i => sign (n-a i)
  let r := mkMat m m fun i j => sign n * racah n n (2*a i) n p (2*a j) * atQ g.sq j /
    (atQ g.q i * atQ g.q j)
  let mut form := mkMat m m fun i j => if i = j then src.trace * (p+1 : ℕ) * atQ g.sq i else 0
  for (ell, u, v, weight) in src.detection do
    if g.lo ≤ u && u < g.lo+m && g.lo ≤ v && v < g.lo+m then
      let i := u-g.lo
      let k := v-g.lo
      let c := weight * sign (v+(n+p)/2) * (p+1 : ℕ) * atQ g.q i * atQ g.q k *
        atQ g.tri i * atQ g.tri k * racah (2*u) n p n (2*v) (2*ell)
      let old := form.getD k #[]
      let row := Array.ofFn (n := m) fun (j : Fin m) =>
        atQ old j.val + c * (readQ r i j.val - if j.val = i then 1/2 else 0)
      form := form.setIfInBounds k row
  let grams := src.grams.map fun (j, b) => (j, buildSpins n j, b)
  let adj := mkMat m m fun i k =>
    (grams.map fun (j, ds, b) =>
      if ds.lo ≤ a i && a i < ds.lo+ds.dim && ds.lo ≤ a k && a k < ds.lo+ds.dim then
        let u := a i - ds.lo
        let v := a k - ds.lo
        sign n * (p+1 : ℕ) * atQ g.q i * atQ g.q k * atQ g.tri i * atQ g.tri k *
          racah (2*a i) n j (2*a k) n p * readBlock b u v / (atQ ds.q u * atQ ds.q v)
      else 0).sum
  let residual := mkMat m m fun i j => readQ form i j - sumQ m (fun k => readQ r k i * readQ adj k j)
  let sym := mkMat m m fun i j => (readQ residual i j+readQ residual j i)/2
  let keep := ((List.range m).filter fun i => (n-a i)%2 == 0).toArray
  let timesR := mkMat m keep.size fun i j => sumQ m fun k =>
    (1+phase i * phase k) * readQ sym i k * readQ r k (keep.getD j 0)
  return mkMat keep.size keep.size fun i j =>
    let u := keep.getD i 0
    let v := keep.getD j 0
    (readQ sym u v + sumQ m (fun k => readQ r k u * readQ timesR k j))/3

/-- Exact, shape-aware comparison against a block whose positivity is kernel-checked. -/
def agrees (M : Mat) (p : Input) : Bool :=
  M.size == p.dim && (List.range p.dim).all (fun i => (M.getD i #[]).size == p.dim &&
    (List.range p.dim).all (fun j => readQ M i j == readBlock p i j))

noncomputable def asMatrix (dim : ℕ) (M : Mat) : Matrix (Fin dim) (Fin dim) ℂ :=
  fun i j => ((readQ M i.val j.val : ℚ) : ℂ)

/-- The entrywise certificate transports positive definiteness to the reconstructed matrix. -/
theorem posDef_of_agrees {M : Mat} {p : Input} (hm : agrees M p = true) (hp : p.Positive) :
    (asMatrix p.dim M).PosDef := by
  have h : asMatrix p.dim M = block p.den p.entry := by
    ext i j
    simp only [agrees, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hm
    have h' := (hm.2 i.val i.isLt).2 j.val j.isLt
    dsimp only [asMatrix]
    rw [h']
    simp [block, Input.entry, lookup, readBlock]
  rw [h]
  exact hp

end Sector
end FiveLoss.Endpoint
