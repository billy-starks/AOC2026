import Aoc2026.Util

inductive Waypoint where
  | Red
  | Orange
  | Yellow
  | Green
  | Blue
  | Violet
  deriving BEq

def Waypoint.fromChar?
  | 'r' => some Waypoint.Red
  | 'o' => some Waypoint.Orange
  | 'y' => some Waypoint.Yellow
  | 'g' => some Waypoint.Green
  | 'b' => some Waypoint.Blue
  | 'v' => some Waypoint.Violet
  | _ => none

def Waypoint.toInt : Waypoint -> Int
  | Waypoint.Red => 0
  | Waypoint.Orange => 1
  | Waypoint.Yellow => 2
  | Waypoint.Green => 3
  | Waypoint.Blue => 4
  | Waypoint.Violet => 5

def Waypoint.distance (a : Waypoint) (b : Waypoint) :=
  let modDistance := (b.toInt - a.toInt) % 6
  if modDistance = 0 then 6 else modDistance

def Waypoint.toChar
  | Waypoint.Red => 'r'
  | Waypoint.Orange => 'o'
  | Waypoint.Yellow => 'y'
  | Waypoint.Green => 'g'
  | Waypoint.Blue => 'b'
  | Waypoint.Violet => 'v'

structure Program where
  waypoints : List Waypoint

def Program.toString (x : Program) : String :=
  x.waypoints.map Waypoint.toChar |> String.ofList

instance : ToString (Waypoint) where
  toString x := x.toChar.toString

instance : ToString (Program) where
  toString := Program.toString

def toProgram (program : String) : Program :=
  .map Waypoint.fromChar? program.chars.toList |> List.reduceOption |> Program.mk

def programDistance (program : String) : Int :=
  let prog := toProgram program
  let accumDistance (accum: Int × Waypoint) (waypoint: Waypoint) :=
    let (sum, lastWaypoint) := accum
    (sum + lastWaypoint.distance waypoint, waypoint)
  let (finalDistance, _) := prog.waypoints.foldl accumDistance (0, Waypoint.Red)
  finalDistance

#eval Waypoint.Red.distance Waypoint.Yellow
#eval programDistance "roygbv"

def day2p1 (filename : String) : IO Int := do
  let program ← readFile filename |>.map String.trimAscii |>.map String.Slice.toString
  pure (programDistance program)

#eval day2p1 "test/day2.txt"
#eval day2p1 "test/day2-1.txt"
#eval day2p1 "test/day2-2.txt"

#eval day2p1 "input/day2.txt"

def distanceMaximizeSort (program : Program) : Program :=
  let waypoints := program.waypoints
  let rCount := waypoints.count Waypoint.Red
  let oCount := waypoints.count Waypoint.Orange
  let yCount := waypoints.count Waypoint.Yellow
  let gCount := waypoints.count Waypoint.Green
  let bCount := waypoints.count Waypoint.Blue
  let vCount := waypoints.count Waypoint.Violet
  let newWaypoints := List.replicate rCount Waypoint.Red ++ List.replicate vCount Waypoint.Violet ++ List.replicate bCount Waypoint.Blue
                    ++ List.replicate gCount Waypoint.Green ++ List.replicate yCount Waypoint.Yellow ++ List.replicate oCount Waypoint.Orange
  Program.mk newWaypoints

#eval distanceMaximizeSort $ toProgram "roygbv"
#eval distanceMaximizeSort (toProgram "roygbv")

def x := (toProgram "rovgby").toString
#eval x

#eval (toProgram "rovgby")

def day2p2 (filename : String) : IO Int := do
  let data ← readFile filename |>.map String.trimAscii |>.map String.Slice.toString
  let newProgram := distanceMaximizeSort $ toProgram data
  pure (programDistance newProgram.toString)

#eval distanceMaximizeSort (toProgram "vrvbvg") |> toString |> programDistance
#eval distanceMaximizeSort (toProgram "groovyyoyo") |> toString |> programDistance
#eval distanceMaximizeSort (toProgram "roygbvroygbvroygbv") |> toString |> programDistance

#eval day2p2 "input/day2.txt"
