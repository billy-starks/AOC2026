import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic
import Std.Data.HashMap.Iterator
import Aoc2026.Util

open Std

structure Graph where
  adjacency : HashMap Nat (HashSet Nat)
  deriving Repr, Inhabited

def Graph.new :=
  Graph.mk HashMap.emptyWithCapacity

def Graph.linkOneWay (g : Graph) (a : Nat) (b : Nat) : Graph :=
  let (aSet, adj) := g.adjacency.getThenInsertIfNew? a HashSet.emptyWithCapacity
  let updatedASet := match aSet with
    | none => (adj.get! a).insert b
    | some aSet => aSet.insert b
  let adj := adj.insert a updatedASet
  { g with adjacency := adj}

def Graph.link (g : Graph) (a : Nat) (b : Nat) : Graph :=
  g |>.linkOneWay a b |>.linkOneWay b a

def Graph.linkToAll (g : Graph) (a : Nat) (bs : List Nat) : Graph :=
  bs.foldl (fun g b => g.link a b) g

def testGraph := (Graph.new) |>.link 3 5 |>.link 3 4 |>.link 2 6 |>.link 6 7
#eval testGraph

def Graph.neighbors (g : Graph) (n : Nat) : HashSet Nat :=
  g.adjacency.get! n

#eval testGraph.neighbors 3

def Graph.bfs_helper (g : Graph) (steps : Nat) (visited : HashSet Nat) (new : HashSet Nat) : (HashSet Nat × HashSet Nat) :=
  if steps = 0 then (visited, new) else
  let nextNeighbors := g.neighbors <$> new.toList |>.map HashSet.toList |>.flatten |> HashSet.ofList
  let newNew := nextNeighbors.diff visited
  let newVisited := visited.union nextNeighbors
  bfs_helper g (steps-1) newVisited newNew

def Graph.bfs (g : Graph) (node : Nat) (steps : Nat) : HashSet Nat :=
  g.bfs_helper steps HashSet.emptyWithCapacity (HashSet.ofList [node]) |>.fst

#eval testGraph.bfs 5 5

def Graph.findCorners (g : Graph) : List Nat :=
   let corners := g.adjacency.filter (fun _ neighbors => neighbors.size == 2)
   corners.keys

def exampleGraph := Graph.new |>.link 7 8 |>.linkToAll 6 [9,8] |>.linkToAll 1 [4,6] |>.linkToAll 5 [7,6,2] |>.linkToAll 9 [2, 4] |>.link 3 1 |>.link 8 3
#eval exampleGraph

#eval exampleGraph.findCorners

def Graph.findCenter (g : Graph) : List Nat :=
  let corners := g.findCorners
  match corners with
  | [] => []
  | _ =>
    let rec bfs_intersect (steps : Nat) : List Nat :=
      if steps >= g.adjacency.size then [] else
      let bfses := (g.bfs · steps) <$> corners
      let intersection := bfses.foldl HashSet.inter (HashSet.ofList g.adjacency.keys)
      if intersection.size >= 1 then intersection.toList else bfs_intersect (steps + 1)
    bfs_intersect 1

#eval exampleGraph.findCenter

def String.toGraph (s : String) : Graph :=
  let lines := s.splitOn "\n"
  let links : List (Graph -> Graph) :=
    lines.flatMap $ fun line => match line.splitOn "-" with
      | [first, rest] =>
          rest.splitOn "," |>.map $ fun r =>
            (fun g => g.link first.toNat! r.toNat!)
      | _ => []
  links.foldl (fun g f => f g) Graph.new

#eval "3-1,2,4".toGraph

def testInput := "7-8
6-9,8
1-4,6
5-7,6,2
9-2,4
3-1
8-3"

#eval testInput.toGraph.findCenter

def day6p1 (filename : String) : IO Nat := do
  let data ← readTrimmedLinesIntoString filename
  let graph := data.toGraph
  let center := graph.findCenter
  match center with
  | [c] => pure c
  | _ => throw $ .userError s!"Center is {center} instead of a single node"

#eval day6p1 "input/day6.txt"

structure OrientedGraph extends Graph where
  coordinates : HashMap Nat (Int × Int)
  reverseMap : HashMap (Int × Int) Nat
  deriving Inhabited

def Graph.buildAxis (g : Graph) (start : Nat) (toNeighbor : Nat) : List Nat :=
  let level1 := g.neighbors start
  if !level1.contains toNeighbor then [] else

  let rec helper (g : Graph) (curAxis : List Nat) (start : Nat) (to : Nat) : List Nat :=
    if curAxis.length >= g.adjacency.size then curAxis else
    let level1 := g.neighbors start
    let level2 := level1.erase to |>.toList |>.flatMap (g.neighbors ·  |>.toList) |> HashSet.ofList
    let neighborNeighbors := g.neighbors to
    let remainingNeighbor := neighborNeighbors.diff level2
    match remainingNeighbor.toList with
    | [next] => helper g (curAxis ++ [next]) to next
    | _ => curAxis
  helper g [start, toNeighbor] start toNeighbor

def bigTest := "
1-2,6,7
2-3,7
3-8,4
4-5,9
5-10
6-7,11
7-8,12
8-9,13
9-10,14
10-15
11-12,16
12-13,17
13-14,18
14-15,19
15-20
16-17,21
17-18,22
18-19,23
19-20,24
20-25
21-22
22-23
23-24
24-25
".toGraph


#eval testInput.toGraph.buildAxis 6 9
#eval bigTest.buildAxis 25 20

def OrientedGraph.getCoords (g : OrientedGraph) (n : Nat) :=
  g.coordinates.get? n

def OrientedGraph.fromCoords (g : OrientedGraph) (coords : Int × Int) :=
  g.reverseMap.get? coords

def OrientedGraph.assignCoords (g : OrientedGraph) (n : Nat) (coords : Int × Int) : OrientedGraph :=
  let newCoords := g.coordinates.insert n coords
  let newReverse := g.reverseMap.insert coords n
  OrientedGraph.mk g.toGraph newCoords newReverse

def invert : [Hashable α] -> [BEq α] -> [Hashable β] -> [BEq β] -> HashMap α β -> HashMap β α := fun map => map.toList.foldl (fun rev (k,v) => rev.insert v k) ∅

def OrientedGraph.imposeOrientation (g : Graph) : Option OrientedGraph := Id.run do
  let topLeft := g.findCorners[0]?
  match topLeft with
  | none => return none
  | some corner =>
    let neighbors := g.neighbors corner |>.toList
    match neighbors[0]? with
    | none => return none
    | some right =>
      let xAxis := g.buildAxis corner right
      let mut coordinates : HashMap Nat (Int × Int) := HashMap.emptyWithCapacity
      let mut currentXAxis := xAxis
      let mut y := 0
      while currentXAxis.length > 0 do
        let mut nextXAxis := []
        for i in 0 ... currentXAxis.length do
          let theOneBelow := (g.neighbors currentXAxis[i]!).diff (HashSet.ofList (currentXAxis ++ coordinates.keys)) |>.toList
          match theOneBelow with
          | [x] => nextXAxis := nextXAxis ++ [x]
          | _ => ()
          coordinates := coordinates.insert currentXAxis[i]! (i, y)
        currentXAxis := nextXAxis
        y := y + 1
      some $ OrientedGraph.mk g coordinates $ invert coordinates


def oTest := OrientedGraph.imposeOrientation testInput.toGraph
#eval oTest

#eval oTest.get!.fromCoords (1,2)

def OrientedGraph.rotate90 (g : OrientedGraph) : OrientedGraph := Id.run do
  let maybeCenterCoords := g.getCoords $ g.findCenter[0]!
  match maybeCenterCoords  with
  | none => g
  | some center =>
    let mut newCoords : HashMap Nat (Int × Int) := ∅
    for (label, coords) in g.coordinates do
      let affine := (coords.1 - center.1, coords.2 - center.2)
      let rot := (affine.2, -affine.1)
      let deaffine := (rot.1 + center.1, rot.2 + center.2)
      newCoords := newCoords.insert label deaffine
    OrientedGraph.mk g.toGraph newCoords $ invert newCoords

def OrientedGraph.reflect (g : OrientedGraph) : OrientedGraph := Id.run do
  let maybeCenterCoords := g.getCoords $ g.findCenter[0]!
  match maybeCenterCoords  with
  | none => g
  | some center =>
    let mut newCoords : HashMap Nat (Int × Int) := ∅
    for (label, coords) in g.coordinates do
      let affine := (coords.1 - center.1, coords.2 - center.2)
      let ref := (-affine.1, affine.2)
      let deaffine := (ref.1 + center.1, ref.2 + center.2)
      newCoords := newCoords.insert label deaffine
    OrientedGraph.mk g.toGraph newCoords $ invert newCoords

def takeUntilFirstDifference (l : List (Int × Int)) :=
  match l with
  | [] => []
  | (a,b) :: xs => (a,b) :: (xs.takeWhile fun (c,_) => a = c)

#eval takeUntilFirstDifference [(0,0), (0,1), (0,2), (1,0), (1,1), (1,2)]

instance : ToString OrientedGraph where
  toString g := Id.run do
    let orderedCoords := g.reverseMap.keys.mergeSort $ (fun a b => (a.1 < b.1) ∨ (a.1 = b.1 ∧ a.2 <= b.2))
    let xSpan := takeUntilFirstDifference orderedCoords |>.length
    let mut labels : List String := []
    for coord in orderedCoords do
      labels := labels ++ [(g.reverseMap.get! coord).repr]
    let stringChunks := labels.chunk xSpan
    let lines := String.intercalate "-" <$> stringChunks
    String.intercalate "\n" lines

#eval oTest.get!.rotate90
#eval oTest.get!.rotate90.fromCoords (2,1)
#eval oTest.get!.rotate90.rotate90.fromCoords (2,1)


#eval oTest.get!
#eval oTest.get!.rotate90
#eval oTest.get!.rotate90.rotate90
#eval oTest.get!.rotate90.rotate90.rotate90

#eval oTest.get!.rotate90.reflect.rotate90
#eval oTest.get!.rotate90.rotate90.reflect

def OrientedGraph.translate (g : OrientedGraph) (dist : Int × Int) : OrientedGraph := Id.run do
  let mut newCoords := ∅
  for (label, coord) in g.coordinates do
    newCoords := newCoords.insert label (coord.1 + dist.1, coord.2 + dist.2)
  OrientedGraph.mk g.toGraph newCoords $ invert newCoords

#eval oTest.get!.rotate90.translate (2,3) |>.fromCoords (4,4)

def OrientedGraph.relabel (g : OrientedGraph) (label : Nat) (newCoord : Int × Int) : Option OrientedGraph := do
  let oldCoord ← g.getCoords label
  let dist := (newCoord.1 - oldCoord.1, newCoord.2 - oldCoord.2)
  g.translate dist


def Graph.orientWithLabelMatchingCoordinate (g : Graph) (coordMappings : HashMap Nat (Int × Int)) : Option $ List OrientedGraph := do
  let og ← OrientedGraph.imposeOrientation g
  let allOrientations := [
    og, og.rotate90, og.rotate90.rotate90, og.rotate90.rotate90.rotate90,
    og.reflect, og.reflect.rotate90, og.reflect.rotate90.rotate90, og.reflect.rotate90.rotate90.rotate90
  ]

  -- Relabel all orientations to match one of the mappings
  let (label, coord) ← coordMappings.iter.first?
  let relabeled := allOrientations.filterMap (·.relabel label coord)

  -- Check if the other mappings also match
  let checkMapping (g : OrientedGraph) : Option OrientedGraph := Id.run do
    for (label, coord) in coordMappings do
      if g.fromCoords coord != label then return none
    return some g

  let mappingMatches := relabeled.filterMap checkMapping
  match mappingMatches with
  | [] => none
  | _ => pure mappingMatches


#eval testInput.toGraph.orientWithLabelMatchingCoordinate $ HashMap.ofList [(1, (11, 20)), (2, (10,22)), (3, (12, 20))]


def day6p2 (filename : String) : IO (Int × Int) := do
  let data ← readTrimmedLinesIntoString filename
  let graph := data.toGraph
  let correctOrientations := graph.orientWithLabelMatchingCoordinate $ HashMap.ofList [
    (1, (47, 30)),
    (2, (29, 59)),
    (3, (56, 35))
  ]
  match correctOrientations with
  | none => throw $ .userError "There are no correct orientations"
  | some orientations => match orientations with
    | [orientation] =>
      let coords := orientation.getCoords 2026
      match coords with
      | none => throw $ .userError "Found correct orientation, but didn't find coordinates for ID 2026"
      | some ans => pure ans
    | _ => throw $ .userError "There are more than one correct orientations"


#eval day6p2 "input/day6.txt"

def theGraph (filename : String) : IO Unit := do
  let data ← readTrimmedLinesIntoString filename
  let graph := data.toGraph
  let correctOrientations := graph.orientWithLabelMatchingCoordinate $ HashMap.ofList [
    (1, (47, 30)),
    (2, (29, 59)),
    (3, (56, 35))
  ]
  match correctOrientations with
  | none => throw $ .userError "There are no correct orientations"
  | some orientations => match orientations with
    | [orientation] =>
      let stringGraph : String := toString orientation
      IO.FS.writeFile "output/day6graph.txt" stringGraph
    | _ => throw $ .userError "There are more than one correct orientations"
  pure ()

-- #eval theGraph "input/day6.txt"
