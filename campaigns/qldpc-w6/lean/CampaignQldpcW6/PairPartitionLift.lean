namespace CampaignQldpcW6.PairPartitionLift

def description : String :=
  "Pure algebraic Lean 4 generator for lifted weight-6 Okada-Kasai 5x12 and 6x14 pair-partition CPM CSS codes over Z_p1 x Z_p2."

structure CocycleEntry where
  col : Nat
  b0 : Int
  b1 : Int
  b2 : Int

structure PairPartitionTemplate where
  name : String
  cols : Nat
  xRows : List (List CocycleEntry)
  zRows : List (List CocycleEntry)

def posMod (a : Int) (m : Nat) : Nat :=
  let mi : Int := Int.ofNat m
  ((a % mi + mi) % mi).toNat

def combineShift (p1 p2 c0 c1 c2 : Nat) (b0 b1 b2 : Int) : Nat :=
  let x0 : Int := Int.ofNat (c0 / p2)
  let y0 : Int := Int.ofNat (c0 % p2)
  let x1 : Int := Int.ofNat (c1 / p2)
  let y1 : Int := Int.ofNat (c1 % p2)
  let x2 : Int := Int.ofNat (c2 / p2)
  let y2 : Int := Int.ofNat (c2 % p2)
  let sx := posMod (b0 * x0 + b1 * x1 + b2 * x2) p1
  let sy := posMod (b0 * y0 + b1 * y1 + b2 * y2) p2
  sx * p2 + sy

def groupAdd (p1 p2 a b : Nat) : Nat :=
  let sx := ((a / p2) + (b / p2)) % p1
  let sy := ((a % p2) + (b % p2)) % p2
  sx * p2 + sy

def buildLiftedChecks (tpl : PairPartitionTemplate) (isZ : Bool)
    (p1 p2 c0 c1 c2 : Nat) : List (List Nat) :=
  let ord := p1 * p2
  let baseRows := if isZ then tpl.zRows else tpl.xRows
  let shifts := List.range ord
  baseRows.flatMap fun rowCells =>
    let rowEntries := rowCells.map fun e => (e.col, combineShift p1 p2 c0 c1 c2 e.b0 e.b1 e.b2)
    shifts.map fun s =>
      rowEntries.map fun (col, shift) => col * ord + groupAdd p1 p2 s shift

def ce (col : Nat) (b0 b1 b2 : Int) : CocycleEntry :=
  { col := col, b0 := b0, b1 := b1, b2 := b2 }

def template5x12 : PairPartitionTemplate :=
  { name := "5x12"
    cols := 12
    xRows := [
      [ce 0 0 0 0, ce 1 0 0 0, ce 2 0 0 0, ce 3 0 0 0, ce 4 0 0 0, ce 5 0 0 0],
      [ce 0 0 0 0, ce 1 0 (-1) 0, ce 2 1 (-1) 0, ce 3 (-2) (-1) 5, ce 6 0 0 0, ce 7 0 0 0],
      [ce 2 0 0 0, ce 3 (-1) 0 (-1), ce 4 0 0 (-1), ce 5 0 (-1) 0, ce 8 0 0 0, ce 9 0 0 0],
      [ce 4 0 0 0, ce 5 2 (-2) 0, ce 8 0 0 0, ce 9 1 (-1) 3, ce 10 0 0 0, ce 11 0 0 0],
      [ce 6 0 0 0, ce 7 (-1) 1 (-1), ce 8 (-2) 0 4, ce 9 0 1 0, ce 10 (-1) 0 0, ce 11 (-2) 0 3]
    ]
    zRows := [
      [ce 0 0 0 0, ce 1 0 (-1) 0, ce 2 0 0 0, ce 5 0 (-1) 0, ce 6 (-1) 1 0, ce 10 (-2) 1 0],
      [ce 0 0 0 0, ce 3 0 0 0, ce 6 2 1 (-5), ce 7 0 0 0, ce 9 1 0 1, ce 11 0 1 (-2)],
      [ce 0 0 0 0, ce 5 0 0 0, ce 6 0 0 0, ce 9 0 1 0, ce 10 (-1) 2 (-3), ce 11 (-2) 2 0],
      [ce 1 0 0 0, ce 2 1 0 0, ce 3 0 0 0, ce 4 1 0 0, ce 7 2 1 (-5), ce 8 1 0 0],
      [ce 1 0 0 0, ce 4 0 0 0, ce 7 0 1 0, ce 8 0 0 1, ce 10 0 0 1, ce 11 0 0 0]
    ] }

def template6x14 : PairPartitionTemplate :=
  { name := "6x14"
    cols := 14
    xRows := [
      [ce 0 0 0 0, ce 1 0 0 0, ce 2 0 0 0, ce 4 0 0 0, ce 5 0 0 0, ce 12 0 0 0],
      [ce 0 0 0 0, ce 2 0 1 (-1), ce 3 0 0 0, ce 5 0 (-1) 0, ce 7 0 0 0, ce 13 0 0 0],
      [ce 1 0 0 0, ce 2 0 (-1) 0, ce 4 0 2 (-2), ce 8 0 0 0, ce 9 0 0 0, ce 10 0 0 0],
      [ce 3 0 0 0, ce 4 (-1) 2 (-2), ce 6 0 0 0, ce 7 0 (-1) 1, ce 9 (-1) 1 (-1), ce 10 0 (-2) 2],
      [ce 5 0 0 0, ce 6 0 (-1) 1, ce 7 0 (-1) 2, ce 11 0 0 0, ce 12 0 (-2) 2, ce 13 (-1) 2 (-1)],
      [ce 8 0 0 0, ce 9 0 1 (-1), ce 10 0 (-1) 0, ce 11 0 (-1) (-1), ce 12 0 0 (-1), ce 13 0 3 (-3)]
    ]
    zRows := [
      [ce 0 0 0 0, ce 1 0 0 0, ce 2 0 (-1) 0, ce 3 0 (-2) 1, ce 5 0 (-1) 0, ce 6 0 (-2) 1],
      [ce 0 0 0 0, ce 2 0 0 0, ce 3 0 0 0, ce 7 0 (-1) 1, ce 8 0 1 0, ce 11 0 0 (-1)],
      [ce 0 0 0 0, ce 3 1 (-3) 3, ce 4 0 0 0, ce 7 1 (-3) 3, ce 9 0 (-2) 2, ce 13 0 0 0],
      [ce 1 0 0 0, ce 4 0 2 (-2), ce 5 0 2 (-2), ce 6 1 0 0, ce 12 0 0 0, ce 13 0 3 (-2)],
      [ce 4 0 0 0, ce 6 0 1 (-1), ce 8 0 (-2) 2, ce 9 0 (-1) 1, ce 10 0 (-1) 1, ce 12 0 0 0],
      [ce 5 0 0 0, ce 7 0 1 0, ce 8 0 0 1, ce 10 0 0 1, ce 11 0 0 0, ce 12 0 0 0]
    ] }

end CampaignQldpcW6.PairPartitionLift
