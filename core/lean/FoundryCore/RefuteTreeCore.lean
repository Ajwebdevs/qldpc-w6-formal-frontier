import FoundryCore.Gf2Core
import FoundryCore.Gf2Linear
import FoundryCore.ExactBbCore

namespace FoundryCore.RefuteTreeCore

open FoundryCore.Gf2Core FoundryCore.Gf2Linear FoundryCore.ExactBbCore

def description : String :=
  "GMP-bitmask bytecode refutation-tree checker with O(1) packed table lookups for pure-kernel exact CSS distance proofs."

def testBitFast (x i : Nat) : Bool := Nat.land (Nat.shiftRight x i) 1 == 1

def listToMask : List Nat → Nat
  | [] => 0
  | q :: qs => Nat.lor (Nat.shiftLeft 1 q) (listToMask qs)

def packTableAux (stride : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | shift, x :: xs => Nat.lor (Nat.shiftLeft x shift) (packTableAux stride (shift + stride) xs)

def packTable (stride : Nat) (xs : List Nat) : Nat := packTableAux stride 0 xs

def getTable (table mask stride idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight table (idx * stride)) mask

def packRowCols : List Nat → Nat
  | [] => 0
  | q :: qs => Nat.lor (q + 1) (Nat.shiftLeft (packRowCols qs) 9)

def unpackRowCols : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, packed =>
    let code := Nat.land packed 511
    if code == 0 then [] else (code - 1) :: unpackRowCols fuel (Nat.shiftRight packed 9)

def hasMoreThanBits : Nat → Nat → Bool
  | 0, x => x != 0
  | k + 1, x => if x == 0 then false else hasMoreThanBits k (Nat.land x (x - 1))

def buildColMaskList (n : Nat) (colTree : ListTree) : List Nat :=
  (List.range n).map (fun q => listToMask (getListTree colTree q))

def mask256 : Nat := Nat.shiftLeft 1 256 - 1
def mask128 : Nat := Nat.shiftLeft 1 128 - 1
def mask54 : Nat := Nat.shiftLeft 1 54 - 1
def chkMaskTable (checks : List (List Nat)) : Nat := packTable 256 (checks.map listToMask)
def chkColsTable (checks : List (List Nat)) : Nat := packTable 54 (checks.map packRowCols)
def colMaskTable (n : Nat) (checks : List (List Nat)) : Nat := packTable 128 (buildColMaskList n (buildColChecksTree checks))

def verifyBitTables (n maxColDeg : Nat) (checks : List (List Nat)) : Bool :=
  let m := checks.length
  let cmt := chkMaskTable checks
  let cct := chkColsTable checks
  let colTree := buildColChecksTree checks
  let qmt := packTable 128 (buildColMaskList n colTree)
  let twoPowM := Nat.shiftLeft 1 m
  n ≤ 256 && m < 128 && allRowsValid n checks &&
    (List.range m).all (fun c =>
      let row := checks.getD c []
      let cm := getTable cmt mask256 256 c
      row.length ≤ 6 && unpackRowCols 6 (getTable cct mask54 54 c) == row &&
        (List.range n).all (fun q => testBitFast cm q == elemNat q row)) &&
    (List.range n).all (fun q =>
      let cols := getListTree colTree q
      let qm := getTable qmt mask128 128 q
      cols.length ≤ maxColDeg && qm < twoPowM &&
        (List.range m).all (fun c =>
          elemNat c cols == elemNat q (checks.getD c []) && testBitFast qm c == elemNat q (checks.getD c [])))

inductive StepRes where
  | fail : StepRes
  | ok : Nat → Nat → List Nat → StepRes

def StepRes.isOk : StepRes → Bool
  | .ok _ _ _ => true
  | .fail => false

def checkPackT (cmt unsat freeMask : Nat) : Nat → Nat → Nat → Nat → List Nat → StepRes
  | 0, _, w, l, rs => .ok w l rs
  | k + 1, used, w, l, rs =>
    match l with
    | l' + 1 =>
      let c := Nat.land w 255
      if testBitFast unsat c then
        let fc := Nat.land (getTable cmt mask256 256 c) freeMask
        if Nat.land used fc == 0 then checkPackT cmt unsat freeMask k (Nat.lor used fc) (Nat.shiftRight w 8) l' rs
        else .fail
      else .fail
    | 0 =>
      match rs with
      | [] => .fail
      | nw :: nrs =>
        let c := Nat.land nw 255
        if testBitFast unsat c then
          let fc := Nat.land (getTable cmt mask256 256 c) freeMask
          if Nat.land used fc == 0 then checkPackT cmt unsat freeMask k (Nat.lor used fc) (Nat.shiftRight nw 8) 7 nrs
          else .fail
        else .fail

def checkBranchT (go : List Nat → Nat → Nat → Nat → Nat → List Nat → StepRes)
    (qmt : Nat) (picked : List Nat) (unsat freeMask : Nat) : Nat → Nat → Nat → Nat → List Nat → StepRes
  | 0, _, w, l, rs => .ok w l rs
  | fuel + 1, packedCols, w, l, rs =>
    let code := Nat.land packedCols 511
    if code == 0 then .ok w l rs
    else
      let q := code - 1
      let bit := Nat.shiftLeft 1 q
      let restCols := Nat.shiftRight packedCols 9
      if Nat.land freeMask bit == 0 then checkBranchT go qmt picked unsat freeMask fuel restCols w l rs
      else
        let freeNext := Nat.xor freeMask bit
        match go (q :: picked) (Nat.xor unsat (getTable qmt mask128 128 q)) freeNext w l rs with
        | .ok w' l' rs' => checkBranchT go qmt picked unsat freeNext fuel restCols w' l' rs'
        | .fail => .fail

def nextByteT (w l : Nat) (rs : List Nat) : Nat × Nat × Nat × List Nat :=
  match l with
  | l' + 1 => (Nat.land w 255, Nat.shiftRight w 8, l', rs)
  | 0 => match rs with | [] => (255, 0, 0, []) | nw :: nrs => (Nat.land nw 255, Nat.shiftRight nw 8, 7, nrs)

def checkTreeT (cmt cct qmt : Nat) (basisTree : PackedTree) (pivots : List Nat) (maxColDeg : Nat) :
    Nat → List Nat → Nat → Nat → Nat → Nat → List Nat → StepRes
  | 0, picked, unsat, _, w, l, rs =>
    let (op, w1, l1, rs1) := nextByteT w l rs
    if op == 0 then if unsat != 0 then .ok w1 l1 rs1 else .fail
    else if op == 1 then if unsat == 0 && inBasisTree basisTree pivots picked then .ok w1 l1 rs1 else .fail
    else .fail
  | rem + 1, picked, unsat, freeMask, w, l, rs =>
    let (op, w1, l1, rs1) := nextByteT w l rs
    if op == 0 then
      if hasMoreThanBits ((rem + 1) * maxColDeg) unsat then .ok w1 l1 rs1 else .fail
    else if op == 1 then
      if unsat == 0 && inBasisTree basisTree pivots picked then .ok w1 l1 rs1 else .fail
    else if op == 2 then
      let (c, w2, l2, rs2) := nextByteT w1 l1 rs1
      if testBitFast unsat c && Nat.land (getTable cmt mask256 256 c) freeMask == 0 then .ok w2 l2 rs2 else .fail
    else if op < 128 then
      let k := op - 3
      if rem + 1 < k then checkPackT cmt unsat freeMask k 0 w1 l1 rs1 else .fail
    else
      let c := op - 128
      if testBitFast unsat c then
        checkBranchT (checkTreeT cmt cct qmt basisTree pivots maxColDeg rem)
          qmt picked unsat freeMask 6 (getTable cct mask54 54 c) w1 l1 rs1
      else .fail

def rootFreeMask (n root : Nat) : Nat := Nat.xor (Nat.shiftLeft 1 n - 1) (Nat.shiftLeft 1 (root + 1) - 1)
def rootUnsat (n : Nat) (checks : List (List Nat)) (root : Nat) : Nat := getTable (colMaskTable n checks) mask128 128 root

def verifyBlockStream (n : Nat) (checks : List (List Nat)) (basis pivots : List Nat)
    (period maxColDeg maxWeight block : Nat) (words : List Nat) : Bool :=
  let root := block * period
  let basisTree := buildPackedTree 7 (basis.map (expandBitsToBytes 8))
  (checkTreeT (chkMaskTable checks) (chkColsTable checks) (colMaskTable n checks)
    basisTree pivots maxColDeg (maxWeight - 1) [root] (rootUnsat n checks root)
    (rootFreeMask n root) 0 0 words).isOk

def splitStatesAux (qmt : Nat) (picked : List Nat) (unsat freeMask : Nat) : Nat → Nat → List (List Nat × Nat × Nat)
  | 0, _ => []
  | fuel + 1, packedCols =>
    let code := Nat.land packedCols 511
    if code == 0 then []
    else
      let q := code - 1
      let bit := Nat.shiftLeft 1 q
      let restCols := Nat.shiftRight packedCols 9
      if Nat.land freeMask bit == 0 then splitStatesAux qmt picked unsat freeMask fuel restCols
      else
        let freeNext := Nat.xor freeMask bit
        (q :: picked, Nat.xor unsat (getTable qmt mask128 128 q), freeNext) ::
          splitStatesAux qmt picked unsat freeNext fuel restCols

def blockSplitStates (n : Nat) (checks : List (List Nat)) (period block c0 : Nat) : List (List Nat × Nat × Nat) :=
  let root := block * period
  let qmt := colMaskTable n checks
  splitStatesAux qmt [root] (getTable qmt mask128 128 root) (rootFreeMask n root) 6 (getTable (chkColsTable checks) mask54 54 c0)

def verifySplitChild (n : Nat) (checks : List (List Nat)) (basis pivots : List Nat)
    (period maxColDeg maxWeight block c0 childIdx : Nat) (words : List Nat) : Bool :=
  match (blockSplitStates n checks period block c0)[childIdx]? with
  | none => false
  | some (picked, unsat, freeMask) =>
    let basisTree := buildPackedTree 7 (basis.map (expandBitsToBytes 8))
    (checkTreeT (chkMaskTable checks) (chkColsTable checks) (colMaskTable n checks)
      basisTree pivots maxColDeg (maxWeight - 2) picked unsat freeMask 0 0 words).isOk

end FoundryCore.RefuteTreeCore
