namespace CampaignQldpcW6.BreakthroughLift

def description : String :=
  "Pure algebraic Lean 4 generator for cyclic-lifted weight-6 breakthrough templates keller_518 (6x14) and f8x18_a (8x18 acyclic forest, b1=5)."

structure BtEntry where
  col : Nat
  b0 : Int
  b1 : Int
  b2 : Int
  b3 : Int
  b4 : Int

structure BtTemplate where
  name : String
  cols : Nat
  xRows : List (List BtEntry)
  zRows : List (List BtEntry)

def posMod (a : Int) (m : Nat) : Nat :=
  let mi : Int := Int.ofNat m
  ((a % mi + mi) % mi).toNat

def combineShift5 (p c0 c1 c2 c3 c4 : Nat) (e : BtEntry) : Nat :=
  posMod (e.b0 * Int.ofNat c0 + e.b1 * Int.ofNat c1 + e.b2 * Int.ofNat c2 +
    e.b3 * Int.ofNat c3 + e.b4 * Int.ofNat c4) p

def buildBtChecks (tpl : BtTemplate) (isZ : Bool) (p c0 c1 c2 c3 c4 : Nat) : List (List Nat) :=
  let baseRows := if isZ then tpl.zRows else tpl.xRows
  let shifts := List.range p
  baseRows.flatMap fun rowCells =>
    let rowEntries := rowCells.map fun e => (e.col, combineShift5 p c0 c1 c2 c3 c4 e)
    shifts.map fun s => rowEntries.map fun (col, sh) => col * p + (s + sh) % p

def e5 (col : Nat) (b0 b1 b2 b3 b4 : Int) : BtEntry :=
  { col := col, b0 := b0, b1 := b1, b2 := b2, b3 := b3, b4 := b4 }

def templateKeller518 : BtTemplate :=
  { name := "keller_518", cols := 14
    xRows := [
      [e5 0 0 0 0 0 0, e5 1 0 0 0 0 0, e5 2 0 0 0 0 0, e5 5 0 0 0 0 0, e5 9 0 0 0 0 0, e5 10 0 0 0 0 0],
      [e5 0 0 0 0 0 0, e5 2 (-1) 2 (-1) 0 0, e5 3 0 0 0 0 0, e5 4 0 0 0 0 0, e5 5 1 0 0 0 0, e5 12 0 0 0 0 0],
      [e5 1 0 0 0 0 0, e5 2 (-1) 1 (-1) 0 0, e5 4 (-2) (-1) 0 0 0, e5 7 0 0 0 0 0, e5 8 0 0 0 0 0, e5 13 0 0 0 0 0],
      [e5 3 0 0 0 0 0, e5 4 (-2) 2 (-1) 0 0, e5 6 0 0 0 0 0, e5 7 0 2 0 0 0, e5 9 0 1 0 0 0, e5 10 0 3 (-1) 0 0],
      [e5 5 0 0 0 0 0, e5 6 0 (-1) 0 0 0, e5 7 2 0 1 0 0, e5 11 0 0 0 0 0, e5 12 2 0 0 0 0, e5 13 1 1 0 0 0],
      [e5 8 0 0 0 0 0, e5 9 1 0 0 0 0, e5 10 0 1 (-1) 0 0, e5 11 (-2) 1 (-1) 0 0, e5 12 1 (-1) 0 0 0, e5 13 0 2 (-1) 0 0]
    ]
    zRows := [
      [e5 0 0 0 0 0 0, e5 1 (-1) 2 (-1) 0 0, e5 2 (-1) 2 (-1) 0 0, e5 7 0 1 0 0 0, e5 9 0 0 0 0 0, e5 13 (-1) 2 (-1) 0 0],
      [e5 0 0 0 0 0 0, e5 1 0 0 0 0 0, e5 5 1 0 0 0 0, e5 6 1 (-1) 0 0 0, e5 8 0 0 0 0 0, e5 9 1 0 0 0 0],
      [e5 1 0 0 0 0 0, e5 3 (-2) (-1) 0 0 0, e5 4 (-2) (-1) 0 0 0, e5 6 (-2) (-1) 0 0 0, e5 10 0 0 0 0 0, e5 11 (-2) 0 0 0 0],
      [e5 2 0 0 0 0 0, e5 3 1 (-2) 1 0 0, e5 4 (-1) 0 0 0 0, e5 5 0 0 0 0 0, e5 8 1 (-1) 1 0 0, e5 13 1 1 0 0 0],
      [e5 2 0 0 0 0 0, e5 6 0 (-3) 1 0 0, e5 10 0 0 0 0 0, e5 11 (-1) (-2) 1 0 0, e5 12 1 (-2) 1 0 0, e5 13 1 (-1) 1 0 0],
      [e5 3 0 0 0 0 0, e5 7 0 0 1 0 0, e5 8 0 0 1 0 0, e5 9 0 1 0 0 0, e5 10 0 1 0 0 0, e5 12 0 0 0 0 0]
    ] }

def templateF8x18a : BtTemplate :=
  { name := "f8x18_a", cols := 18
    xRows := [
      [e5 0 0 0 0 0 0, e5 2 0 0 0 0 0, e5 3 0 0 0 0 0, e5 7 0 0 0 0 0, e5 8 0 0 0 0 0, e5 12 0 0 0 0 0],
      [e5 0 0 0 0 0 0, e5 3 0 0 0 1 0, e5 9 0 0 0 0 0, e5 10 0 0 0 0 0, e5 16 0 0 0 0 0, e5 17 0 0 0 0 0],
      [e5 2 0 0 0 0 0, e5 3 (-1) 0 0 0 0, e5 5 0 0 0 0 0, e5 6 0 0 0 0 0, e5 11 0 0 0 0 0, e5 13 0 0 0 0 0],
      [e5 4 0 0 0 0 0, e5 5 0 0 0 0 0, e5 10 (-2) 1 (-1) (-1) 0, e5 11 1 (-2) 1 0 (-1), e5 15 0 0 0 0 0, e5 17 0 (-1) 1 (-1) (-1)],
      [e5 6 0 0 0 0 0, e5 7 (-1) 1 (-1) 0 0, e5 10 (-1) 1 (-1) (-1) 0, e5 13 1 0 0 0 0, e5 14 0 0 0 0 0, e5 15 (-1) 1 (-1) 0 1],
      [e5 4 0 0 0 0 0, e5 8 0 0 0 0 0, e5 9 0 0 0 0 (-1), e5 11 0 0 0 0 0, e5 12 (-1) 1 (-1) 0 0, e5 13 1 0 0 1 (-1)],
      [e5 1 0 0 0 0 0, e5 2 0 0 0 0 0, e5 7 (-1) 0 0 0 0, e5 14 0 0 1 0 0, e5 16 (-1) 1 0 (-1) 0, e5 17 (-1) 1 0 (-2) 0],
      [e5 0 0 0 0 0 0, e5 1 1 0 0 0 0, e5 5 3 (-1) 1 0 (-1), e5 6 1 0 0 0 0, e5 8 1 0 0 (-1) 0, e5 14 1 1 0 0 0]
    ]
    zRows := [
      [e5 1 0 0 0 0 0, e5 2 0 0 0 0 0, e5 3 0 0 0 0 0, e5 6 0 0 0 0 0, e5 9 0 0 0 (-1) 0, e5 13 1 0 0 0 0],
      [e5 1 0 0 0 0 0, e5 2 0 0 0 (-1) 0, e5 8 0 0 0 (-1) 0, e5 11 0 0 0 (-1) 0, e5 16 (-1) 1 0 (-2) 0, e5 17 (-1) 1 0 (-2) 0],
      [e5 2 0 0 0 0 0, e5 3 (-1) 0 0 0 0, e5 4 1 (-1) 1 0 0, e5 7 (-1) 0 0 0 0, e5 10 (-1) 0 0 (-1) 0, e5 12 0 0 0 0 0],
      [e5 4 0 0 0 0 0, e5 5 0 0 0 0 0, e5 10 (-3) 3 (-2) (-1) 1, e5 11 0 0 0 0 0, e5 14 (-2) 2 (-1) 0 1, e5 16 (-3) 3 (-2) (-1) 1],
      [e5 6 0 0 0 0 0, e5 7 (-1) 1 (-1) 0 0, e5 11 0 0 0 0 0, e5 12 (-1) 1 (-1) 0 0, e5 14 0 1 0 0 0, e5 15 (-1) 2 (-1) 0 1],
      [e5 5 0 0 0 0 0, e5 8 (-2) 1 (-1) (-1) 1, e5 9 (-2) 1 (-1) (-1) 0, e5 10 (-2) 1 (-1) (-1) 0, e5 12 (-2) 1 (-1) (-1) 1, e5 13 0 0 0 0 0],
      [e5 0 0 0 0 0 0, e5 3 0 0 0 0 0, e5 6 1 0 0 0 0, e5 15 0 1 (-1) 0 1, e5 16 0 0 0 0 0, e5 17 0 0 0 (-1) 0],
      [e5 0 0 0 0 0 0, e5 1 1 0 0 0 0, e5 4 0 0 0 0 1, e5 7 0 0 0 0 0, e5 9 0 0 0 0 0, e5 15 0 0 0 0 1]
    ] }

end CampaignQldpcW6.BreakthroughLift
