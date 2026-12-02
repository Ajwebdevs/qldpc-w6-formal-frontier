import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear

namespace FoundryCore.ExactBbCore

open FoundryCore.Gf2Core FoundryCore.Gf2Linear

def description : String :=
  "Kernel-reducible connected-circuit branch-and-bound distance refuter, tree-consistency verifier, and cyclic-shift invariance checker."

inductive ListTree where
  | empty : ListTree
  | leaf : List Nat → ListTree
  | node : Nat → ListTree → ListTree → ListTree

def buildListTreeAux : Nat → List (List Nat) → ListTree × List (List Nat)
  | 0, [] => (.empty, [])
  | 0, x :: xs => (.leaf x, xs)
  | k + 1, xs =>
    let (l, r1) := buildListTreeAux k xs
    let (r, r2) := buildListTreeAux k r1
    (.node (2 ^ k) l r, r2)

def buildListTree (depth : Nat) (xs : List (List Nat)) : ListTree :=
  (buildListTreeAux depth xs).1

def getListTree : ListTree → Nat → List Nat
  | .empty, _ => []
  | .leaf v, _ => v
  | .node half l r, idx => if idx < half then getListTree l idx else getListTree r (idx - half)

def singletonListTree : Nat → Nat → Nat → ListTree
  | 0, _, v => .leaf [v]
  | k + 1, idx, v =>
    let half := 2 ^ k
    if idx < half then .node half (singletonListTree k idx v) .empty
    else .node half .empty (singletonListTree k (idx - half) v)

def mergeListTree : ListTree → ListTree → ListTree
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (a ++ b)
  | .node h l1 r1, .node _ l2 r2 => .node h (mergeListTree l1 l2) (mergeListTree r1 r2)
  | t, _ => t

def buildColChecksAux : Nat → Nat → List (List Nat) → ListTree × List (List Nat)
  | 0, _, [] => (.empty, [])
  | 0, rIdx, row :: rest =>
    (row.foldl (fun t c => mergeListTree t (singletonListTree 8 c rIdx)) .empty, rest)
  | k + 1, rIdx, rs =>
    let (l, r1) := buildColChecksAux k rIdx rs
    let (r, r2) := buildColChecksAux k (rIdx + 2 ^ k) r1
    (mergeListTree l r, r2)

def buildColChecksTree (rows : List (List Nat)) : ListTree :=
  (buildColChecksAux 7 0 rows).1

def filterFree (banBefore : Nat) (banned : List Nat) : List Nat → List Nat
  | [] => []
  | q :: qs =>
    if banBefore ≤ q && !(elemNat q banned) then q :: filterFree banBefore banned qs
    else filterFree banBefore banned qs

def toggleAll (xs ys : List Nat) : List Nat :=
  xs.foldl (fun acc x => toggleSorted x acc) ys

def allDisjoint (used : List Nat) : List Nat → Bool
  | [] => true
  | q :: qs => if elemNat q used then false else allDisjoint used qs

def scanUnsatPack (checkTree : ListTree) (banBefore : Nat) (banned : List Nat) (limit : Nat)
    (bestLen : Nat) (bestFree : List Nat) (used : List Nat) (packed : Nat) :
    List Nat → Bool × List Nat
  | [] => (false, bestFree)
  | c :: cs =>
    let fc := filterFree banBefore banned (getListTree checkTree c)
    let len := fc.length
    if len == 0 then (true, [])
    else
      let (usedNext, packedNext) :=
        if allDisjoint used fc then (fc ++ used, packed + 1) else (used, packed)
      if limit < packedNext then (true, [])
      else if len < bestLen then
        scanUnsatPack checkTree banBefore banned limit len fc usedNext packedNext cs
      else
        scanUnsatPack checkTree banBefore banned limit bestLen bestFree usedNext packedNext cs

def scanUnsatMrv (checkTree : ListTree) (banBefore : Nat) (banned : List Nat)
    (bestLen : Nat) (bestFree : List Nat) : List Nat → Bool × List Nat
  | [] => (false, bestFree)
  | c :: cs =>
    let fc := filterFree banBefore banned (getListTree checkTree c)
    let len := fc.length
    if len == 0 then (true, [])
    else if len < bestLen then scanUnsatMrv checkTree banBefore banned len fc cs
    else scanUnsatMrv checkTree banBefore banned bestLen bestFree cs

def pivotMaskUnsorted (vec : List Nat) : Nat → Nat → List Nat → Nat
  | _, acc, [] => acc
  | idx, acc, p :: rest =>
    pivotMaskUnsorted vec (idx + 1) (if elemNat p vec then acc + 2 ^ idx else acc) rest

def inBasisTree (basisTree : PackedTree) (pivots : List Nat) (picked : List Nat) : Bool :=
  allBytesEven 8 (sumPackedTree basisTree (pivotMaskUnsorted picked 0 0 pivots) + supportToPacked picked)

def refuteBranch (go : List Nat → List Nat → List Nat → Bool)
    (colTree : ListTree) (picked unsat : List Nat) : List Nat → List Nat → Bool
  | _, [] => true
  | bAcc, q :: qs =>
    let bNext := q :: bAcc
    if go (q :: picked) (toggleAll (getListTree colTree q) unsat) bNext
    then refuteBranch go colTree picked unsat bNext qs
    else false

def refuteDfs (checkTree colTree : ListTree) (basisTree : PackedTree) (pivots : List Nat)
    (maxColDeg banBefore : Nat) : Nat → List Nat → List Nat → List Nat → Bool
  | 0, picked, unsat, _ =>
    if unsat.isEmpty then inBasisTree basisTree pivots picked
    else true
  | rem + 1, picked, unsat, banned =>
    if unsat.isEmpty then inBasisTree basisTree pivots picked
    else
      let uLen := unsat.length
      if (rem + 1) * maxColDeg < uLen then true
      else
        let (pruned, mrvFree) :=
          if rem + 1 < uLen then
            scanUnsatPack checkTree banBefore banned (rem + 1) 999 [] [] 0 unsat
          else
            scanUnsatMrv checkTree banBefore banned 999 [] unsat
        if pruned then true
        else
          refuteBranch (refuteDfs checkTree colTree basisTree pivots maxColDeg banBefore rem)
            colTree picked unsat banned mrvFree

def refuteBlockRange (checks : List (List Nat)) (basis pivots : List Nat)
    (period maxColDeg maxWeight startBlock countBlocks : Nat) : Bool :=
  let checkTree := buildListTree 7 checks
  let colTree := buildColChecksTree checks
  let basisTree := buildPackedTree 7 (basis.map (expandBitsToBytes 8))
  (List.range countBlocks).all fun idx =>
    let root := (startBlock + idx) * period
    let unsat := getListTree colTree root
    refuteDfs checkTree colTree basisTree pivots maxColDeg (root + 1) (maxWeight - 1) [root] unsat []

def refuteSide (checks : List (List Nat)) (basis pivots : List Nat)
    (period numBlocks maxColDeg maxWeight : Nat) : Bool :=
  refuteBlockRange checks basis pivots period maxColDeg maxWeight 0 numBlocks

def verifyTreesConsistent (n : Nat) (checks : List (List Nat)) (maxColDeg : Nat) : Bool :=
  let checkTree := buildListTree 7 checks
  let colTree := buildColChecksTree checks
  let m := checks.length
  n ≤ 256 && m < 128 && allRowsValid n checks &&
    (List.range m).all (fun r => getListTree checkTree r == checks.getD r []) &&
    (List.range n).all fun q =>
      let cols := getListTree colTree q
      isStrictlySortedBelow m cols && cols.length ≤ maxColDeg &&
        (List.range m).all fun r => elemNat r cols == elemNat q (getListTree checkTree r)

def shiftQubit (period s q : Nat) : Nat :=
  (q / period) * period + ((q % period) + s) % period

def rowMatchesShift (period : Nat) (r r' : List Nat) : Bool :=
  r.length == r'.length && r.all fun q => elemNat (shiftQubit period 1 q) r'

def isShiftInvariantMatrix (n period : Nat) (rows : List (List Nat)) : Bool :=
  0 < period && allRowsValid n rows &&
    rows.all fun r => rows.any fun r' => rowMatchesShift period r r'

end FoundryCore.ExactBbCore
