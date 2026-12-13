import Std

/-! Local order counts on a completed six-cycle. The representatives
outside the cycle occur in a fixed order. They are distinct, even if
two of their neighborhood masks coincide. -/
namespace SixRoutes

inductive Last where
  | start
  | anchor (i : Nat)
  | outside (mask : Nat)
  deriving DecidableEq, Repr
open Last

def toAnchor (prev : Last) (j : Nat) : Bool :=
  match prev with
  | outside f => f.testBit j
  | _ => true

def toOutside (prev : Last) (mask : Nat) : Bool :=
  match prev with
  | start => true
  | anchor i => mask.testBit i
  | outside _ => false

/-- Fill k more positions. An anchor is removed when used. The given
outside representatives must all be used, in order. -/
def choices : Nat → List Nat → List Nat → Last → Nat
 | 0, _, seq, _ => if seq.isEmpty then 1 else 0
 | k+1, avail, seq, prev =>
   if seq.length > k+1 ∨ avail.length + seq.length < k+1 then 0 else
   (if seq.length = k+1 then 0 else
     (avail.map fun j => if toAnchor prev j then
       choices k (avail.erase j) seq (anchor j)
     else 0).sum) +
   (match seq with
    | [] => 0
    | mask::t => if toOutside prev mask then choices k avail t (outside mask) else 0)

def rooted (seq : List Nat) := choices 5 [1,2,3,4,5] seq (anchor 0)

def seqs (alphabet : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => alphabet.flatMap fun i => (seqs alphabet k).map (i :: ·)

/-- E={0,2,4} has mask 21. F={0,3} has mask 9. -/
def both (k : Nat) := seqs [21,9] k

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem rooted_counts :
    rooted [] = 120 ∧
    (both 1).map rooted = [132,48] ∧
    (both 2).map rooted = [18,8,8,0] ∧
    (both 3).map rooted = [2,0,0,0,0,0,0,0] := by decide

/-- One marked pair 01, or a singleton 2,3,4,5. Enlarging singleton
neighborhoods 0 and 1 to 01 cannot decrease the count. -/
def tests (k : Nat) := seqs [3,4,8,16,32] k

def unrooted (seq : List Nat) := choices 8 [0,1,2,3,4,5] seq start

theorem two_outside :
    (tests 2).all (fun w => unrooted w ≤ 144) = true := by decide

theorem three_outside :
    (tests 3).all (fun w => unrooted w ≤ 12) = true := by decide

#print axioms rooted_counts
#print axioms two_outside
#print axioms three_outside

/- Four anchors numbered 0,1,2,3 form a clique. A path of order eight
uses four distinct exterior representatives, since they are independent.
List entries below are their neighborhoods in path order, with
repetition of a mask allowed for distinct representatives. -/
def four (seq : List Nat) := choices 8 [0,1,2,3] seq start

/-- Two disjoint pairs, masks 3 and 12. -/
def disjointPattern : List Nat → Nat
 | [i,j,k,l] => if i == j && k == l && i != k then 4 else 0
 | _ => 0

theorem two_pairs :
    (seqs [3,12] 4).all (fun w => four w == disjointPattern w) = true := by decide

/-- Three pairs centered at 0. Up to reversal the first pair occurs
twice and the other two labels occur once each. -/
def doubleFirst : List Nat → Bool
 | [i,j,k,l] => i == j && i != k && i != l && k != l
 | _ => false

theorem three_rays :
    (seqs [3,5,9] 4).all (fun w =>
      four w == (if doubleFirst w || doubleFirst w.reverse then 1 else 0)) = true := by decide

/-- The extra chord leaves only one representative at anchor 3.
It has mask 13 = {0,2,3}. The other three representatives are given
in order. Sum over the four possible positions of the special one. -/
def placements (w : List Nat) : Nat :=
  ((List.range 4).map fun i => four (w.take i ++ [13] ++ w.drop i)).sum

theorem exceptional :
    (seqs [3,5] 4).all (fun w => four w == 0) = true ∧
    (seqs [3,5] 3).all (fun w => placements w ≤ 12) = true := by decide

#print axioms two_pairs
#print axioms three_rays
#print axioms exceptional
end SixRoutes
