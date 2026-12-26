import Aoc2026.Util
import Std.Data.HashMap.Basic

open Std

inductive BoardPiece where
| Obstruction
| BlankTrace
| HortTrace
| VertTrace
| TraceF
| Trace7
| TraceL
| TraceJ
deriving BEq, DecidableEq, Hashable, Repr

def BoardPiece.ofChar (c : Char) : Except String BoardPiece :=
  match c with
  | '#' => pure .Obstruction
  | '.' => pure .BlankTrace
  | '-' => pure .HortTrace
  | '|' => pure .VertTrace
  | 'F' => pure .TraceF
  | '7' => pure .Trace7
  | 'L' => pure .TraceL
  | 'J' => pure .TraceJ
  | _ => throw s!"Can't parse character '{c}' to BoardPiece"

def Char.toBoardPiece := BoardPiece.ofChar

def BoardPiece.toChar (p : BoardPiece) : Char :=
  match p with
  | .Obstruction => '#'
  | .BlankTrace => '.'
  | .HortTrace => '-'
  | .VertTrace => '|'
  | .TraceF => 'F'
  | .TraceL => 'L'
  | .TraceJ => 'J'
  | .Trace7 => '7'

def Char.ofBoardPiece := BoardPiece.toChar

def BoardPiece.canConnect (p : BoardPiece) : Bool := match p with
  | .Obstruction | .BlankTrace => False
  | _ => True

structure Board where
  pieces : List $ List BoardPiece -- Base board state
  additions : HashMap (Nat × Nat) BoardPiece -- Additional pieces being built
  blanks : Nat -- Number of blank traces in board
  deriving BEq

def Board.coordUnflat (b : Board) : List $ List (Nat × Nat) :=
  if h: b.pieces.length = 0 then [] else
  let yMax := b.pieces.length
  let xMax := b.pieces[0].length
  let coords := List.range yMax |>.map
    fun y => List.range xMax |>.map
      fun x => (x,y)
  coords

def Board.ofString (s : String) : Except String Board := do
  let charGrid := s.splitOn "\n" |>.map (·.toList)
  let pieces ← charGrid.mapM (·.mapM (·.toBoardPiece))
  let blanks := pieces.map (·.map (if · == .BlankTrace then 1 else 0))
              |>.map (·.sum) |>.sum
  pure $ Board.mk pieces ∅ blanks

def String.toBoard := Board.ofString

def smallTest := "F-7
|#|
L-."

#eval smallTest.toBoard

def Board.get (b : Board) (x : Nat) (y : Nat) : Except String BoardPiece := do
  if h: b.additions.contains (x,y) then pure b.additions[(x,y)] else
  let row ← b.pieces[y]?.getDM (throw s!"y-index invalid in get {(x,y)}")
  let val ← row[x]?.getDM (throw s!"x-index invalid in get {(x,y)}")
  pure val

#eval smallTest.toBoard >>= (·.get 3 2)

def offsetConnects (offset : Int × Int) (piece : BoardPiece) : Bool :=
  if piece = BoardPiece.BlankTrace then True else
  match offset with
  | (1, 0) => (piece == .HortTrace || piece == .Trace7 || piece == .TraceJ)
  | (-1, 0) => (piece == .HortTrace || piece == .TraceF || piece == .TraceL)
  | (0, -1) => (piece == .VertTrace || piece == .Trace7 || piece == .TraceF)
  | (0, 1) => (piece == .VertTrace || piece == .TraceJ || piece == .TraceL)
  | _ => False

def offsetToNode (o1 : Int × Int) (o2 : Int × Int) : Option BoardPiece :=
  let sorted := [o1,o2].mergeSort (fun (x1,y1) (x2,y2) => x1 < x2 || ((x1 = x2) && y1 <= y2))
  match sorted with
  | [(-1, 0), (1, 0)] => pure .HortTrace
  | [(-1, 0), (0, -1)] => pure .TraceJ
  | [(-1, 0), (0, 1)] => pure .Trace7
  | [(0, -1), (0, 1)] => pure .VertTrace
  | [(0, -1), (1, 0)] => pure .TraceL
  | [(0, 1), (1, 0)] => pure .TraceF
  | _ => none

def Board.addTrace (b : Board) (x : Nat) (y : Nat) : Except String Board := do
  if h: b.pieces.length = 0 then return b else
  let piece ← b.get x y
  if piece ≠ .BlankTrace then return b else

  -- Get board pieces adjacent to (x,y), along with offsets
  let adjacents := [(x-1,y), (x+1,y), (x,y-1), (x,y+1)]
    |>.filter (· ≠ (x,y))
    |>.filter (·.snd < b.pieces.length)
    |>.filter (·.fst < b.pieces[0].length)
    |>.map $ fun coords =>
      let offset : Int × Int := (coords.fst - (x:Int), coords.snd - (y:Int))
      (offset, b.get coords.fst coords.snd)

  -- Handle Except
  let adjacents := adjacents.map fun ((x,y), eBoard) =>
    eBoard.map (fun piece => (x,y,piece))
  let adjacents ← adjacents.mapM id

  -- Can't wire through obstructions; filter out
  let adjacents := adjacents.filter (fun (_, _, piece) => piece ≠ .Obstruction)

  -- Filter to adjacent nodes that can connect to this node
  let adjacents := adjacents.filter (fun (x,y,piece) =>
    offsetConnects (x,y) piece
  )

  -- If two adjacent nodes have traces connected to this node, then this node must
  -- connect to both of them. It should be impossible for three or four nodes to
  -- all connect to this node
  let adjacentTraces := adjacents.filter fun (_,_,piece) => piece.canConnect

  if hj: adjacentTraces.length = 2 then
    let (x1, y1, _) := adjacentTraces[0]
    let (x2, y2, _) := adjacentTraces[1]
    let newPiece := offsetToNode (x1,y1) (x2,y2)
    match newPiece with
    | none => pure ()
    | some piece => return {b
      with additions := b.additions.insert (x,y) piece
           blanks := b.blanks - 1
    }


  -- Otherwise, if there are exactly two adjacent nodes left, then we can connect with
  -- the appropriate node

  if hi: adjacents.length ≠ 2 then
    pure b
  else
    let (x1, y1, _) := adjacents[0]
    let (x2, y2, _) := adjacents[1]
    let newPiece := offsetToNode (x1,y1) (x2,y2)
    match newPiece with
    | none => pure b
    | some piece => pure {b
      with additions := b.additions.insert (x,y) piece
           blanks := b.blanks - 1
    }


#eval do
  let board ← smallTest.toBoard
  let board ← board.addTrace 2 2
  board.get 2 2


def Board.addTraceSinglePass (b : Board) : Except String Board := do
  -- Run addTrace on each coordinate once
  let coords := b.coordUnflat.flatten
  let newBoard ← coords.foldlM (fun b coord => b.addTrace coord.fst coord.snd) b
  pure newBoard

def Board.toString (b : Board) : String :=
  let chars := b.coordUnflat.map fun row =>
    row.map fun coord =>
      match (b.get coord.fst coord.snd) with
      | .error _ => '?'
      | .ok p => p.toChar
  let strings := chars.map String.ofList
  String.intercalate "\n" strings

instance : ToString Board where
  toString := Board.toString

def Board.addTraceMax (b : Board) : Except String Board := do
  -- Run addTraceSingePass until the number of blanks stops decreasing
  -- dbg_trace "Starting trace max\n\n"
  let mut lastBoard := b
  let mut currentBoard ← b.addTraceSinglePass
  -- dbg_trace s!"Last: \n{lastBoard}\n\n\nCurrent:\n{currentBoard}\n"


  while currentBoard.blanks < lastBoard.blanks do
    -- dbg_trace "Next trace\n\n"
    lastBoard := currentBoard
    currentBoard ← lastBoard.addTraceSinglePass
    -- dbg_trace s!"Last: \n{lastBoard}\n\n\nCurrent:\n{currentBoard}\n"

  pure currentBoard

def testBoard := "...#..
......
F...F.
L..7..
......
...#.."

#eval do
  let board ← testBoard.toBoard
  let board ← board.addTraceSinglePass
  pure board

#eval do
  let board ← testBoard.toBoard
  let board ← board.addTraceMax
  pure board

def Board.additionMicroseconds (b : Board) : Nat := Id.run do
  let mut ms := 0
  for ((x,y), piece) in b.additions do
    let base := match piece with
    | .VertTrace => 2
    | .HortTrace => 3
    | .TraceF => 5
    | .Trace7 => 7
    | .TraceL => 11
    | .TraceJ => 13
    | _ => 0
    let positionFactor := 1 + y + (1000*x)
    ms := ms + (base * positionFactor)
  ms

def Board.allMicroseconds (b : Board) : Nat := Id.run do
  let mut ms := 0
  let pieces := b.coordUnflat.flatten.map (fun c => (c, b.get c.fst c.snd))
  for ((x,y), ePiece) in pieces do
    match ePiece with
    | .error _ => continue
    | .ok piece =>
      let base := match piece with
      -- suspiciously prime scores
      | .VertTrace => 2
      | .HortTrace => 3
      | .TraceF => 5
      | .Trace7 => 7
      | .TraceL => 11
      | .TraceJ => 13
      | _ => 0
      let positionFactor := 1 + y + (1000*x)
      let value := (base * positionFactor)
      ms := ms + value
      -- dbg_trace s!"At {(x,y)}, for '{piece.toChar}' base is {base}; ps is {positionFactor}"
      -- dbg_trace s!"Added {value}; Accumulated {ms}"
      -- dbg_trace s!""
  ms

#eval do
  let board ← testBoard.toBoard
  let board ← board.addTraceMax
  pure board.allMicroseconds

#eval do
  let board ← smallTest.toBoard
  let board ← board.addTraceMax
  pure board.allMicroseconds

def largerTest := "..........
.|.F..|...
..|....-..
...L.F-..J
L...#...-.
.....-...|
..7#L..|..
|.........
..||..-.-.
.........."

#eval do
  let board ← largerTest.toBoard
  let board ← board.addTraceMax
  pure board

#eval do
  let board ← largerTest.toBoard
  let board ← board.addTraceMax
  pure board.allMicroseconds

def day9p1 (filename : String) : IO Nat := do
  let data ← readTrimmedLinesIntoString filename
  let eBoard : Except String Nat := do
    let board ← data.toBoard
    let board ← board.addTraceMax
    pure board.allMicroseconds
  IO.ofExcept eBoard

#eval day9p1 "input/day9.txt"
