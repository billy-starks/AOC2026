import Aoc2026.Util
import Std.Data.HashSet.Basic

open Std

inductive Assembly where
  | AccAdd (x : Int)
  | AccConvult (x : Int)
  | IfLessThan (x : Int) (a : Assembly)
  | IfGreaterThan (x : Int) (a : Assembly)
  deriving Repr, BEq, Hashable

structure Accumulator where
  acc : Int
  deriving Repr

def Accumulator.new (seed : Int) :=
  Accumulator.mk seed

def Accumulator.execInst (acc : Accumulator) (a : Assembly) : Accumulator :=
  match a with
  | .AccAdd x => {acc with acc := acc.acc + x}
  | .AccConvult x => {acc with acc := x - acc.acc}
  | .IfLessThan x a => if acc.acc < x then acc.execInst a else acc
  | .IfGreaterThan x a => if acc.acc > x then acc.execInst a else acc

def parseArith (s : String) : Option Assembly :=
  let pieces := s.split " " |>.toStringList
  match pieces with
  | ["acc", "+", b] => do
    let b ← b.toInt?
    return .AccAdd b
  | [b, "-", "acc"] => do
    let b ← b.toInt?
    return .AccConvult b
  | _ => none

def parseIfPart (s : String) (a : Assembly) : Option Assembly :=
  let pieces := s.split " " |>.toStringList
  match pieces with
  | ["acc", "<", b] => do
    let b ← b.toInt?
    return .IfLessThan b a
  | ["acc", ">", b] => do
    let b ← b.toInt?
    return .IfGreaterThan b a
  | _ => none

def String.toAssembly (s : String) : List Assembly := Id.run do
  let lines := s.splitOn "\n" |>.map (·.trimAscii)
  let assembly : List Assembly := lines.filterMap fun line => do
    let eqSplit := line.split " = "
    let [_, inst] := (eqSplit.toList) | none
    let ifSplit := inst.split " if " |>.toList
    if h: ifSplit.length = 2 then
      let arithPart ← parseArith ifSplit[0].toString
      let ifPart ← parseIfPart ifSplit[1].toString arithPart
      return ifPart
    else if h: ifSplit.length = 1 then
      parseArith ifSplit[0].toString
    else
      none
  assembly

def testAssembly := "acc = acc + 48 if acc < 460
acc = 1538 - acc
acc = 2109 - acc if acc > 1055
acc = acc + 513
acc = acc + -8 if acc > 1554
acc = 3937 - acc
acc = 4773 - acc if acc > 2385
acc = acc + 1 if acc > 2380
acc = 4765 - acc if acc < 2382
acc = acc + -1 if acc < 2384
acc = 4769 - acc if acc < 2385
acc = acc + -359".toAssembly

#eval Id.run do
  let accum := Accumulator.new 2026
  testAssembly.foldl (fun acc assem => acc.execInst assem) accum

def day11p1 (filename : String) : IO Int := do
  let data ← readTrimmedLinesIntoString filename
  let assems := data.toAssembly
  let acc := Accumulator.new 2026
  let acc := assems.foldl (fun acc assem => acc.execInst assem) acc
  pure (acc.acc)

#eval day11p1 "input/day11.txt"


structure ReverseAccumulator (α : Type u) [BEq α] [Hashable α]  where
  acc : HashSet α
  cache: HashMap (α × Assembly) (HashSet α)
  deriving Repr

def ReverseAccumulator.new (seed : Int) :=
  ReverseAccumulator.mk (HashSet.ofList [seed]) ∅

def ReverseAccumulator.andThen
{α: Type u} [BEq α] [Hashable α]
(r : ReverseAccumulator α) (f : α -> HashSet α ) (inst : Assembly)
: ReverseAccumulator α :=
  let results : List (HashSet α) := r.acc.toList.map fun e =>
    let cacheKey := (e, inst)
    if h: r.cache.contains cacheKey then r.cache[cacheKey] else f e
  let cacheUpdate := r.acc.toList.zip results
  let cacheUpdate := HashMap.ofList $ cacheUpdate.map (fun l => ((l.fst, inst), l.snd))
  let set := results.foldl HashSet.union ∅
  {r with
    acc := set
    cache := r.cache.union cacheUpdate

  }

def ReverseAccumulator.execInst (r : ReverseAccumulator Int) (a : Assembly) : ReverseAccumulator Int :=
  match a with
  | .AccAdd x => r.andThen (fun acc => {acc - x}) (.AccAdd x)
    -- If (c x)(acc) = x - acc
    -- Then its inverse (d x)(acc) = -(acc - x)
    -- ((c x) is also its own inverse, but I didn't realize that at first)
    -- ((c x) is effectively a reflection across x)
  | .AccConvult x => r.andThen (fun acc => {-(acc - x)}) (.AccConvult x)

  -- For ifs, need to look ahead (back) to see if current value was
  -- actually reachable from the if condition. Can branch into multiple values
  -- - If lookback value matches condition:
  --   - Then current value was reachable from lookback value
  --   - Otherwise, lookback value couldn't reach current value
  -- - If current value doesn't match condition
  --   - Then current value was reachable from current value
  --   - Otherwise, current value couldn't reach current value
  -- So each if can branch into 0, 1, or 2 values
  | .IfLessThan x a => r.andThen (fun acc => Id.run do
      let lookback := {r with acc := {acc}}.execInst a |>.acc.toList[0]!
      let mut reachable := HashSet.emptyWithCapacity
      if lookback < x then
        reachable := reachable.insert lookback
      if !(acc < x) then
        reachable := reachable.insert acc
      reachable) (.IfLessThan x a)
  | .IfGreaterThan x a => r.andThen (fun acc => Id.run do
      let lookback := {r with acc := {acc}}.execInst a |>.acc.toList[0]!
      let mut reachable := HashSet.emptyWithCapacity
      if lookback > x then
        reachable := reachable.insert lookback
      if !(acc > x) then
        reachable := reachable.insert acc
      reachable) (.IfGreaterThan x a)

#eval Id.run do
  let accum := ReverseAccumulator.new 2026
  let ans := testAssembly.reverse.foldl (fun acc assem => acc.execInst assem) accum
  ans.acc.toList.mergeSort

def day11p2 (filename : String) : IO Int := do
  let data ← readTrimmedLinesIntoString filename
  let reverseAssems := data.toAssembly.reverse |>.take 4
  let acc := ReverseAccumulator.new 2026
  let acc := reverseAssems.foldl (fun acc assem => acc.execInst assem) acc
  pure (acc.acc.size)

#eval day11p2 "input/day11.txt"


-- Reverse accumulator works for small input, but takes too long on test input

-- Is there a way to compute number of solutions without computing every solution?
-- Add and convult never change number of solutions: only if statements do
-- But something like
--  acc = acc + 7
--  acc = acc + 4 if acc < 10
-- Could be rewritten as
--  acc = acc + 4 if acc < 3
--  acc = acc + 7

-- There should be a way to rewrite and reorder statements so that all of the
-- if statements float to the top of the program

-- If we rewrite the entire program as
-- A1 if x1
-- A2 if x2
-- ...
-- An if xn
-- B1
-- B2
-- ..
-- Bm

-- Then we compute the Bs in reverse to a single value

-- This should at least minimize the number of computations, since all of the branching
-- happens at the end. But there are still potentially 2^86 different solutions.

-- Can we reduce the number of ifs?

-- If we have this
--  acc = acc + 3 if acc > 7
--  acc = acc + 5 if acc > 5

-- If acc >7, then (acc + 5) > 5, so this could be
--   acc = acc + 8 if acc > 7 else acc + 5

-- Maybe adding 'else' to the logic simplifies things
--   acc = acc + 5 if acc < 7
-- is the same as
--   acc = acc + 5 if acc < 7 else acc

-- For ifs with the same inequality:
--   acc = acc + a1 if acc < x1
--   acc = acc + a2 if acc < x2

-- When (x1+a1) < x2, this reduces to
--  acc = acc + (a1+a2) if acc < x1 else
