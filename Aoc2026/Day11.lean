import Aoc2026.Util

inductive Assembly where
  | AccAdd (x : Int)
  | AccConvult (x : Int)
  | IfLessThan (x : Int) (a : Assembly)
  | IfGreaterThan (x : Int) (a : Assembly)
  deriving Repr

structure Accumulator where
  acc : Int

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
