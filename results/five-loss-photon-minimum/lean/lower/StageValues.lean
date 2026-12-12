import EndpointStages
import EndpointInputs
import Lean.Data.Json.Printer

open FiveLoss.Endpoint FiveLoss.Endpoint.Sector
open Lean

def strings (q : Array ℚ) : Array String := q.map toString

def spinJson (s : Spins) : Json := Json.mkObj [⟨"lo", toJson s.lo⟩, ⟨"dim", toJson s.dim⟩,
  ⟨"sq", toJson (strings s.sq)⟩, ⟨"q", toJson (strings s.q)⟩, ⟨"tri", toJson (strings s.tri)⟩]

def matJson (m : Mat) : Json := toJson (m.map strings)

def main (args : List String) : IO Unit := do
  let n := (args[0]?.getD "0").toNat!
  let p := (args[1]?.getD "0").toNat!
  let s := if n=26 then compact26 else compact27
  let g := buildSpins n p
  let r := rotation n p g
  let f := detectionForm s p g r
  let a := adjoint n p g (gramData s)
  let sym := symmetrize g r f a
  let grams := (gramData s).map fun (j,d,_) => Json.mkObj [⟨"j",toJson j⟩,⟨"spin",spinJson d⟩]
  IO.println (Json.mkObj [⟨"g",spinJson g⟩,⟨"r",matJson r⟩,⟨"f",matJson f⟩,⟨"a",matJson a⟩,⟨"sym",matJson sym⟩,⟨"grams",toJson grams⟩]).compress
