import Std.Data.HashSet
import Aoc2026.Util
open Std


abbrev PosNat := {n : Nat // 1 <= n}

structure Square where
  square ::
  topLeft : Nat × Nat
  width: PosNat
  deriving Repr, DecidableEq, Hashable


instance : Coe PosNat Nat := ⟨Subtype.val⟩

inductive GridPiece
  | Tree
  | Ground
  deriving Repr, BEq

def GridPiece.fromChar? : Char -> Except String GridPiece
  | '#' => .ok Tree
  | '.' => .ok Ground
  | unknown => .error s!"Can't parse unknown character '{unknown}'"

abbrev Grid (α : Type) := Array (Array α)

def Grid.fromString (sGrid : String) : Grid Char :=
  sGrid.splitOn "\n" |>.map String.toList |>.map List.toArray |> List.toArray

def Option.toExcept (opt : Option α) (err : String) : Except String α :=
  match opt with
  | some a => .ok a
  | none => .error err

def Grid.get (g : Grid α) (horIndex : Nat) (vertIndex : Nat) : Except String α := do
  let row ← g[vertIndex]?.toExcept s!"Vertical index {vertIndex} is out of bounds"
  let value ← row[horIndex]?.toExcept s!"Horizontal index {horIndex} is out of bounds"
  pure (value)

def toGridPieces (cGird : Grid Char) : Except String (Grid GridPiece) :=
  cGird.mapM (·.mapM GridPiece.fromChar?)

def testGrid := "#.#.#
.....
#.#..
.....
#.#.#"

def cGrid := Grid.fromString testGrid
#eval cGrid
#eval  toGridPieces cGrid

#eval cGrid.get 2 0


def findSquare (fromX : Nat) (fromY : Nat) (fromWidth : Nat) (g : Grid GridPiece) : Except String (Option Square) :=
  match fromWidth with
  | 0 => pure (none)
  | n+1 => do
      let topLeft ← g.get fromX fromY
      if topLeft != GridPiece.Tree then return none
      let topRight ← g.get (fromX + n + 1) fromY
      let bottomLeft ← g.get fromX (fromY + n + 1)
      let bottomRight ← g.get (fromX + n + 1) (fromY + n + 1)
      if (topRight == GridPiece.Tree && bottomLeft == GridPiece.Tree && bottomRight == GridPiece.Tree) then return (Square.square (fromX, fromY) (⟨n+1, by omega⟩))
      let smallerSquare ← findSquare fromX fromY n g
      pure (smallerSquare)

#eval (toGridPieces cGrid) >>= findSquare 0 0 0

-- def findAllSquaresWithTopLeft (x : Nat) (y : Nat) (g : Grid GridPiece) : Except String (List Square) := do
--   let gridHeight := g.size
--   let gridWidth := if h : 0 < g.size then (g[0]'h).size else 0
--   let maxWidth := min (gridWidth - x - 1) (gridHeight - y - 1)
--   let widestSquare ← findSquare x y maxWidth g

--   let rec helper (lastSquare : Option Square) (g : Grid GridPiece) : Except String (List Square) := do
--     match lastSquare with
--       | none => pure []
--       | Square.square topLeft width =>
--           let nextSquare ← findSquare topLeft.1 topLeft.2 (width-1) g
--           let rest ← helper nextSquare g
--           pure ((Square.square topLeft width) :: rest)

--   helper widestSquare g

def isSquareAt (x : Nat) (y : Nat) (width : Nat) (g : Grid GridPiece) : Except String Bool := do
  let tl ← g.get x y
  let tr ← g.get (x+width) y
  let bl ← g.get x (y+width)
  let br ← g.get (x+width) (y+width)
  pure (List.all [tl,tr,bl,br] (fun x => x == GridPiece.Tree) )

def findAllSquaresWithTopLeft (x : Nat) (y : Nat) (g : Grid GridPiece) : Except String (List Square) := do
  let gridHeight := g.size
  let gridWidth := if h : 0 < g.size then (g[0]'h).size else 0
  let maxWidth := min (gridWidth - x - 1) (gridHeight - y - 1)

  let widths := List.range maxWidth |>.reverse

  widths.filterMapM fun width => do
    let isSquare ← isSquareAt x y (width+1) g
    if isSquare then
      return some (Square.square (x,y) ⟨width+1,by omega⟩)
    else
      return none

#eval (toGridPieces cGrid) >>= findAllSquaresWithTopLeft 0 0

def findAllSquares (g : Grid GridPiece) : Except String (List Square) := do
  let ys := List.range g.size |>.reverse
  let xs := if h : 0 < g.size then List.range g[0].size |>.reverse else []
  let points := xs.flatMap fun a => ys.map fun b => (a,b)
  let squares ← points.mapM fun (x,y) => findAllSquaresWithTopLeft x y g
  pure (squares.flatMap id)

#eval (toGridPieces cGrid) >>= findAllSquares



def day3 (filename : String) : IO Nat := do
  let data ← readTrimmedLinesIntoString filename
  let cGrid := Grid.fromString data
  let grid ← IO.ofExcept $ toGridPieces cGrid
  let squares ← IO.ofExcept $ findAllSquares grid
  pure (squares.length)


#eval day3 "test/day3.txt"
#eval day3 "test/day3-1.txt"
#eval day3 "test/day3-2.txt"

#eval day3 "input/day3.txt"

structure GridPoint where
  x : Nat
  y : Nat
  deriving Repr, BEq, Hashable

structure GridDistance where
  x : Int
  y : Int
  deriving Repr, BEq, Hashable

def GridPoint.taxicabDistance (a: GridPoint) (b: GridPoint) : GridDistance :=
  GridDistance.mk (b.x - a.x) (b.y - a.y)

def GridPoint.move (p: GridPoint) (d: GridDistance) : Option GridPoint :=
  let x := (p.x : Int) + d.x
  let y := (p.y : Int) + d.y
  if x < 0 then none else if y < 0 then none else GridPoint.mk x.toNat y.toNat

def GridDistance.rotate90 (d : GridDistance) : GridDistance :=
  GridDistance.mk (-d.y) d.x

def GridPoint.makeSquareCandidate (p : GridPoint) (d : GridDistance) : Option (List GridPoint) := do
  let p1 := p
  let p2 ← p1.move d
  let p3 ← p2.move d.rotate90
  let p4 ← p3.move d.rotate90.rotate90
  pure [p1,p2,p3,p4]

def GridPoint.makeSquareCandidateForPoint (p1 : GridPoint) (p2 : GridPoint) : Option (List GridPoint) :=
  let d := p1.taxicabDistance p2
  GridPoint.makeSquareCandidate p1 d

structure SparseGrid where
  treePoints : HashSet (GridPoint)

def SparseGrid.isTree (g : SparseGrid) (point : GridPoint) : Bool :=
  g.treePoints.contains point


#eval GridPoint.mk 0 0 |>.makeSquareCandidate $ GridDistance.mk 1 0

#eval GridPoint.mk 4 4 |>.makeSquareCandidateForPoint $ GridPoint.mk 2 2

def SparseGrid.fromString (str : String) : SparseGrid :=
  let data := str.splitOn "\n" |>.map String.trimAscii |>.map String.Slice.toString |>.map String.toList
  let treePoints := data.zipIdx.flatMap fun (row, y) =>
    row.zipIdx.filterMap fun (val, x) =>
      if val == '#' then some (GridPoint.mk x y) else none
  SparseGrid.mk (HashSet.ofList treePoints)

#eval SparseGrid.fromString testGrid

def SparseGrid.checkSquare (g: SparseGrid) (points : List GridPoint) : Bool :=
  points.all (fun p => g.isTree p)

def sc := ((GridPoint.mk 0 0).makeSquareCandidate (GridDistance.mk 2 0))
def sg := SparseGrid.fromString testGrid
#eval sc
#eval sg
#eval sc.map sg.checkSquare

structure RotSquare where
  points: HashSet GridPoint
  deriving BEq, Repr

def SparseGrid.getAllSquares (g : SparseGrid) : List RotSquare :=
  let pointsList := g.treePoints.toList
  let squareList := pointsList.flatMap fun p => pointsList.filterMap fun q =>
    let squareCandidate := p.makeSquareCandidateForPoint q
    match squareCandidate with
    | none => none
    | some points => if (p != q && g.checkSquare points) then some (RotSquare.mk (HashSet.ofList points)) else none
  squareList.eraseDups

#eval sg.getAllSquares

def day3p2 (filename : String) : IO Nat := do
  let data ← readTrimmedLinesIntoString filename
  let sg := SparseGrid.fromString data
  let allSquares := sg.getAllSquares
  return (allSquares.length)

#eval day3p2 "test/day3-3.txt"
#eval day3p2 "test/day3-4.txt"
#eval day3p2 "test/day3-5.txt"
#eval day3p2 "test/day3-6.txt"

#eval day3p2 "input/day3.txt"
