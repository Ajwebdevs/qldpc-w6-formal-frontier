namespace FoundryCore.Gf2Core

def description : String :=
  "Structurally recursive kernel-reducible sparse and GMP byte-packed GF(2) vector arithmetic, orthogonality, 4-cycle, and RREF rank-certificate verifiers."

def isStrictlySortedBelow (bound : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    x < bound &&
      match xs with
      | [] => true
      | y :: _ => x < y && isStrictlySortedBelow bound xs

def containsIndex (target : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if x == target then true else if x > target then false else containsIndex target xs

def toggleSorted (target : Nat) : List Nat → List Nat
  | [] => [target]
  | x :: xs =>
    if target < x then target :: x :: xs
    else if target == x then xs
    else x :: toggleSorted target xs

def xorSorted (xs ys : List Nat) : List Nat := xs.foldl (fun acc x => toggleSorted x acc) ys
def dotParity (xs ys : List Nat) : Bool := xs.foldl (fun acc x => if containsIndex x ys then !acc else acc) false
def xorCombine (rows : List (List Nat)) (indices : List Nat) : List Nat :=
  indices.foldl (fun acc idx => xorSorted acc (rows.getD idx [])) []

def maxSupportWeightAux (best : Nat) : List (List Nat) → Nat
  | [] => best
  | row :: rest => maxSupportWeightAux (if best < row.length then row.length else best) rest

def maxSupportWeight (rows : List (List Nat)) : Nat := maxSupportWeightAux 0 rows
def allRowsValid (n : Nat) (rows : List (List Nat)) : Bool := rows.all (isStrictlySortedBelow n)
def allPairsOrthogonal (rowsA rowsB : List (List Nat)) : Bool :=
  rowsA.all (fun a => rowsB.all (fun b => !(dotParity a b)))

def hasUniquePivotColumns (basis : List (List Nat)) (pivots : List Nat) : Bool :=
  basis.length == pivots.length &&
    isStrictlySortedBelow (pivots.foldl Nat.max 0 + 1) pivots &&
    (List.range basis.length).all fun i =>
      let row := basis.getD i []
      let p := pivots.getD i 0
      containsIndex p row &&
        (List.range basis.length).all fun j => j == i || !(containsIndex (pivots.getD j 0) row)

def verifyRowspaceBasis (rows basis : List (List Nat)) (pivots : List Nat)
    (basisFromRows rowsFromBasis : List (List Nat)) : Bool :=
  hasUniquePivotColumns basis pivots &&
    basisFromRows.length == basis.length &&
    rowsFromBasis.length == rows.length &&
    (List.range basis.length).all (fun i => xorCombine rows (basisFromRows.getD i []) == basis.getD i []) &&
    (List.range rows.length).all (fun j => xorCombine basis (rowsFromBasis.getD j []) == rows.getD j [])

inductive PackedTree where
  | empty : PackedTree
  | leaf : Nat → PackedTree
  | node : Nat → Nat → PackedTree → PackedTree → PackedTree

def buildTreeAux : Nat → List Nat → PackedTree × List Nat
  | 0, [] => (.empty, [])
  | 0, x :: xs => (.leaf x, xs)
  | k + 1, xs =>
    let (l, r1) := buildTreeAux k xs
    let (r, r2) := buildTreeAux k r1
    let half := 2 ^ k
    (.node half (2 ^ half) l r, r2)

def buildPackedTree (depth : Nat) (xs : List Nat) : PackedTree :=
  (buildTreeAux depth xs).1

def getPackedTree : PackedTree → Nat → Nat
  | .empty, _ => 0
  | .leaf v, _ => v
  | .node half _ l r, idx => if idx < half then getPackedTree l idx else getPackedTree r (idx - half)

def sumPackedTree : PackedTree → Nat → Nat
  | .empty, _ => 0
  | .leaf v, m => if m % 2 == 1 then v else 0
  | .node _ splitPow l r, m =>
    if m == 0 then 0 else sumPackedTree l (m % splitPow) + sumPackedTree r (m / splitPow)

def expandBitsToBytes : Nat → Nat → Nat
  | 0, b => b % 2
  | k + 1, b =>
    if b == 0 then 0
    else
      let half := 2 ^ k
      let p2 := 2 ^ half
      expandBitsToBytes k (b % p2) + (256 ^ half) * expandBitsToBytes k (b / p2)

def allBytesPred (pred : Nat → Bool) : Nat → Nat → Bool
  | 0, x => pred x
  | k + 1, x =>
    if x == 0 then true
    else
      let m := 256 ^ (2 ^ k)
      allBytesPred pred k (x % m) && allBytesPred pred k (x / m)

def allBytesEven (depth x : Nat) : Bool := allBytesPred (fun b => b % 2 == 0) depth x
def allBytesLeOne (depth x : Nat) : Bool := allBytesPred (fun b => b <= 1) depth x
def supportToPacked (cols : List Nat) : Nat := cols.foldl (fun acc c => acc + 256 ^ c) 0

def singletonPackedTree : Nat → Nat → Nat → PackedTree
  | 0, _, v => .leaf v
  | k + 1, idx, v =>
    let half := 2 ^ k
    if idx < half then .node half (2 ^ half) (singletonPackedTree k idx v) .empty
    else .node half (2 ^ half) .empty (singletonPackedTree k (idx - half) v)

def mergePackedTree : PackedTree → PackedTree → PackedTree
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (a + b)
  | .node h sp l1 r1, .node _ _ l2 r2 => .node h sp (mergePackedTree l1 l2) (mergePackedTree r1 r2)
  | t, _ => t

def buildColsTreeAux : Nat → Nat → List (List Nat) → PackedTree × List (List Nat)
  | 0, _, [] => (.empty, [])
  | 0, idx, r :: rest =>
    (r.foldl (fun t c => mergePackedTree t (singletonPackedTree 8 c (256 ^ idx))) .empty, rest)
  | k + 1, idx, rs =>
    let (l, r1) := buildColsTreeAux k idx rs
    let (r, r2) := buildColsTreeAux k (idx + 2 ^ k) r1
    (mergePackedTree l r, r2)

def buildPackedColsTree (rows : List (List Nat)) : PackedTree :=
  (buildColsTreeAux 7 0 rows).1

def allPairsOrthogonalPacked (n : Nat) (rowsA rowsB : List (List Nat)) : Bool :=
  n <= 256 && rowsA.length < 128 && rowsB.length < 128 &&
    allRowsValid n rowsA && allRowsValid n rowsB && maxSupportWeight rowsA < 256 &&
    let colTree := buildPackedColsTree rowsB
    rowsA.all (fun row => allBytesEven 7 (row.foldl (fun acc c => acc + getPackedTree colTree c) 0))

def hasZeroFourCyclesPacked (n : Nat) (rows : List (List Nat)) : Bool :=
  n <= 256 && rows.length < 128 && allRowsValid n rows && maxSupportWeight rows < 256 &&
    let colTree := buildPackedColsTree rows
    let rec go (idx : Nat) : List (List Nat) → Bool
      | [] => true
      | row :: rest =>
        let s := row.foldl (fun acc c => acc + getPackedTree colTree c) 0
        if allBytesLeOne 7 (s - row.length * 256 ^ idx) then go (idx + 1) rest else false
    go 0 rows

def checkPivotRow (b rowIdx : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | j, p2 :: rest =>
    if (b / p2) % 2 == (if j == rowIdx then 1 else 0) then checkPivotRow b rowIdx (j + 1) rest
    else false

def hasUniquePivotBits (n : Nat) (basis pivots : List Nat) : Bool :=
  n <= 256 && basis.length == pivots.length && basis.length < 128 &&
    isStrictlySortedBelow n pivots &&
    let pows := pivots.map (fun p => 2 ^ p)
    let limit := 2 ^ n
    let rec go : Nat → List Nat → Bool
      | _, [] => true
      | i, b :: rest => if b < limit && checkPivotRow b i 0 pows then go (i + 1) rest else false
    go 0 basis

def checkZipAll (f : Nat → Nat → Bool) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => if f x y then checkZipAll f xs ys else false
  | _, _ => false

def verifyBitRowspaceBasis (n : Nat) (rows : List (List Nat))
    (basis pivots basisFromRows rowsFromBasis : List Nat) : Bool :=
  n <= 256 && rows.length < 128 && basis.length < 128 &&
    allRowsValid n rows && hasUniquePivotBits n basis pivots &&
    basisFromRows.length == basis.length && rowsFromBasis.length == rows.length &&
    basisFromRows.all (fun m => m < 2 ^ rows.length) &&
    rowsFromBasis.all (fun m => m < 2 ^ basis.length) &&
    let packedRows := rows.map supportToPacked
    let packedBasis := basis.map (expandBitsToBytes 8)
    let rowTree := buildPackedTree 7 packedRows
    let basisTree := buildPackedTree 7 packedBasis
    checkZipAll (fun comb b => allBytesEven 8 (sumPackedTree rowTree comb + b)) basisFromRows packedBasis &&
    checkZipAll (fun comb r => allBytesEven 8 (sumPackedTree basisTree comb + r)) rowsFromBasis packedRows

def pivotCoordsMask (vec : List Nat) (pivots : List Nat) : Nat :=
  let rec go (idx acc : Nat) : List Nat → Nat
    | [] => acc
    | p :: rest => go (idx + 1) (if containsIndex p vec then acc + 2 ^ idx else acc) rest
  go 0 0 pivots

def isInBitRowspace (n : Nat) (vec : List Nat) (basis pivots : List Nat) : Bool :=
  n <= 256 && basis.length < 128 && isStrictlySortedBelow n vec &&
    let basisTree := buildPackedTree 7 (basis.map (expandBitsToBytes 8))
    allBytesEven 8 (sumPackedTree basisTree (pivotCoordsMask vec pivots) + supportToPacked vec)

theorem xorSorted_nil_left (ys : List Nat) : xorSorted [] ys = ys := rfl

theorem dotParity_nil_left (ys : List Nat) : dotParity [] ys = false := rfl

end FoundryCore.Gf2Core
