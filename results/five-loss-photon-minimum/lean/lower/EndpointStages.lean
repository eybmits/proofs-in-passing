import EndpointSector
namespace FiveLoss.Endpoint.Sector

deriving instance DecidableEq for Spins
deriving instance DecidableEq for Input

def rotation (n p : ℕ) (g : Spins) : Mat :=
  mkMat g.dim g.dim fun i j => sign n * racah n n (2*(g.lo+i)) n p (2*(g.lo+j)) * atQ g.sq j /
    (atQ g.q i * atQ g.q j)

def detectionForm (src : Source) (p : ℕ) (g : Spins) (r : Mat) : Mat := Id.run do
  let n := src.n
  let m := g.dim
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
  return form

def gramData (src : Source) : List (ℕ × Spins × Input) :=
  src.grams.map fun (j, b) => (j, buildSpins src.n j, b)

def adjoint (n p : ℕ) (g : Spins) (grams : List (ℕ × Spins × Input)) : Mat :=
  let a := fun i => g.lo+i
  mkMat g.dim g.dim fun i k =>
    (grams.map fun (j, ds, b) =>
      if ds.lo ≤ a i && a i < ds.lo+ds.dim && ds.lo ≤ a k && a k < ds.lo+ds.dim then
        let u := a i - ds.lo
        let v := a k - ds.lo
        sign n * (p+1 : ℕ) * atQ g.q i * atQ g.q k * atQ g.tri i * atQ g.tri k *
          racah (2*a i) n j (2*a k) n p * readBlock b u v / (atQ ds.q u * atQ ds.q v)
      else 0).sum

def symmetrize (g : Spins) (r form adj : Mat) : Mat :=
  let m := g.dim
  let residual := mkMat m m fun i j => readQ form i j - sumQ m (fun k => readQ r k i * readQ adj k j)
  mkMat m m fun i j => (readQ residual i j+readQ residual j i)/2

def average (n : ℕ) (g : Spins) (r sym : Mat) : Mat :=
  let m := g.dim
  let a := fun i => g.lo+i
  let phase := fun i => sign (n-a i)
  let keep := ((List.range m).filter fun i => (n-a i)%2 == 0).toArray
  let timesR := mkMat m keep.size fun i j => sumQ m fun k =>
    (1+phase i * phase k) * readQ sym i k * readQ r k (keep.getD j 0)
  mkMat keep.size keep.size fun i j =>
    let u := keep.getD i 0
    let v := keep.getD j 0
    (readQ sym u v + sumQ m (fun k => readQ r k u * readQ timesR k j))/3

/-- The arithmetic checkpoints below are definitional expansions of the independent reconstruction. -/
theorem slack_stages (s : Source) (p : ℕ) :
  let g := buildSpins s.n p
  let r := rotation s.n p g
  let f := detectionForm s p g r
  let a := adjoint s.n p g (gramData s)
  slack s p = average s.n g r (symmetrize g r f a) := by rfl

end FiveLoss.Endpoint.Sector
