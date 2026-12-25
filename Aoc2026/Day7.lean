import Std.Data.HashMap.Basic
import Std.Data.HashMap
import Aoc2026.Util

open Std

inductive Location where
  | At (x : Int) (y : Int)
  | From (l : String) (x : Int) (y : Int)
  | Between (l1 : String) (l2 : String)
  deriving Repr, BEq, Hashable


structure SearchSpace where
  instruction : HashMap String Location
  cache : HashMap String (Int × Int)
  deriving Repr

def SearchSpace.join (ss1 : SearchSpace) (ss2 : SearchSpace) : Except String SearchSpace :=
  if ss1.instruction != ss2.instruction then Except.error "Tried to join incompatible search spaces" else
  Except.ok $ SearchSpace.mk ss1.instruction $ ss1.cache.union ss2.cache

def SearchSpace.omitInstruction (ss : SearchSpace) (inst : String) : SearchSpace :=
  SearchSpace.mk (ss.instruction.erase inst) ss.cache

def SearchSpace.search (ss : SearchSpace) (needle : String): Except String SearchSpace := do
  if ss.cache.contains needle then return ss else
  let rs := ss.omitInstruction needle
  match h : ss.instruction.get? needle with
    | none => throw s!"Could not resolve instructions for {needle}"
    | some instruction =>
      let updatedCache ← match instruction with
        | .At x y => pure $ ss.cache.insert needle (x,y)
        | .From l x y =>
          let interSearch ← rs.search l
          let (lx, ly) := interSearch.cache.get! l
          pure $ interSearch.cache.insert needle (lx + x, ly + y)
        | .Between l1 l2 =>
          let is1 ← rs.search l1
          let is2 ← (SearchSpace.mk rs.instruction is1.cache).search l2
          let (lx1, ly1) := is2.cache.get! l1
          let (lx2, ly2) := is2.cache.get! l2
          pure $ is2.cache.insert needle ((lx1 + lx2)/2, (ly1 + ly2)/2)
      pure $ SearchSpace.mk ss.instruction updatedCache
  termination_by ss.instruction.size
  decreasing_by
    all_goals
      have needleIn : needle ∈ ss.instruction := by
        rw [HashMap.get?_eq_getElem?] at h
        rw [HashMap.mem_iff_isSome_getElem?]
        rw [h]
        rfl
      have instNotEmpty : ss.instruction.size > 0 := by
        have hpr : ss.instruction.isEmpty = false :=
          HashMap.isEmpty_eq_false_iff_exists_mem.mpr ⟨needle, needleIn⟩
        rw [HashMap.isEmpty_eq_size_eq_zero] at hpr
        simp at hpr
        omega
      simp only [SearchSpace.omitInstruction]
      rw [HashMap.size_erase, ite_eq_left needleIn]
      omega

def SearchSpace.get (ss : SearchSpace) (needle : String) : Except String (Int × Int) := do
  let ss ← ss.search needle
  if h: ss.cache.contains needle then pure ss.cache[needle] else throw s!"{needle} not found"

def ss := SearchSpace.mk (HashMap.ofList [("A", Location.At 0 0), ("B", Location.From "A" (-4) (4)), ("C", Location.Between "A" "B")]) ∅

def parseInt! (x : String) : Int :=
  let chars := x.toList
  if chars[0]? = some '+' then
    let remainingString := String.ofList $ chars.drop 1
    remainingString.toInt!
  else
    x.toInt!

def String.toSearchSpace (s : String) : Except String SearchSpace := do
  let lines := s.splitOn "\n" |>.map String.trimAscii |>.map String.Slice.toString
  let locations ← lines.mapM fun line => match line.splitOn " " with
    | [name, "is", "at", coords] =>
      let coords := coords.splitOn ","
      match coords with
      | [x,y] => pure $ (name, Location.At (parseInt! x) (parseInt! y))
      | _ => throw s!"Couldn't parse coords {coords} in line {line}"
    | [name, "is", coords, "from", fromName] =>
      let coords := coords.splitOn ","
      match coords with
      | [x,y] => pure $ (name, Location.From fromName (parseInt! x) (parseInt! y))
      | _ => throw s!"Couldn't parse coords {coords} in line {line}"
    | [name, "is", "between", l1, "and", l2] => pure $ (name, Location.Between l1 l2)
    | _ => throw s!"Can't parse line '{line}'"
  pure $ SearchSpace.mk (HashMap.ofList locations) ∅


#eval ss.get "C"

def testInput := "A is at 10606,13707
B is +17,-161 from A
C is -91,+60 from D
E is at 10379,13888
G is +0,-0 from H
SHOVEL is between F and C
F is at 9960,13817
D is between E and B"

#eval testInput.toSearchSpace
#eval parseInt! "+17"
#eval parseInt! "-17"
#eval parseInt! "17"

#eval testInput.toSearchSpace >>= (·.search "SHOVEL") >>= (·.get "SHOVEL")

#eval do
  let ss ← testInput.toSearchSpace
  let ss ← ss.search "SHOVEL"
  ss.get "SHOVEL"

def day7p1 (filename : String) : IO (Int × Int) := do
  let data ← readTrimmedLinesIntoString filename
  let ess := do
    let ss ← data.toSearchSpace
    let ss ← ss.search "SHOVEL"
    ss.get "SHOVEL"
  IO.ofExcept ess

#eval day7p1 "input/day7.txt"

def day7p2 (filename : String) : IO (Int × Int) := do
  let data ← readTrimmedLinesIntoString filename
  let ess := do
    let ss ← data.toSearchSpace
    let ss ← ss.search "X"
    ss.get "X"
  IO.ofExcept ess

#eval day7p2 "input/day7.txt"
