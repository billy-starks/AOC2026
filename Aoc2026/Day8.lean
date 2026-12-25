
import Std.Data.HashMap.Basic
open Std

def naiveExtend (chars : List Char) (step : Nat) : List Char :=
  if step = 0 then chars else
  let slice := chars.toSlice (step-1) (2*step - 1)
  chars ++ (slice.toListRev)

#eval naiveExtend "Test".toList 2

def naivePassword (seed : String) (start : Nat) (length : Nat) : String := Id.run do
  let mut chars := seed.toList
  let mut step := 1
  let requiredLength := start + length - 1

  while chars.length < requiredLength do
    chars := naiveExtend chars step
    step := step + 1

  let password := chars.toSlice (start-1) (start-1 + length)
  String.ofList password.toList

#eval naivePassword "abcde" 60 8
#eval naivePassword "wfcvhqpj" 1673 16 -- Day 8 Part 1

abbrev Ref := Nat × Nat

structure AntiCryptoString where
  base : List Char
  extensions : HashMap Nat Ref -- Map index to (referenced indexed, extension length)
  length : Nat

def AntiCryptoString.new (s : String) :=
  AntiCryptoString.mk s.toList ∅ s.length

def AntiCryptoString.extend (s : AntiCryptoString) (ref : Nat) (length : Nat) : AntiCryptoString :=
  {s with
    extensions := s.extensions.insert s.length (ref, length)
    length := s.length + length
  }

def test := AntiCryptoString.new "abcde" |>.extend 0 1 |>.extend 1 2 |>.extend 2 3
#eval test

partial def AntiCryptoString.evaluate (s : AntiCryptoString) (index : Nat) : Option Char := do
  if h: index < s.base.length then s.base[index] else
  let (keyIndex, value) ← s.extensions.toList.find? (fun (k,v) =>
    let extensionLength := v.snd
    k <= index && (k+extensionLength) > index
    )
  let (referenceIndex, length) := value
  let x := (index - keyIndex)
  let reducedIndex := (referenceIndex + length - 1)  - x --ref + len - 1 - x
  s.evaluate reducedIndex

def AntiCryptoString.getStringSlice (s : AntiCryptoString) (start : Nat) (length : Nat) : Option String :=
  let chars := List.range' start length  |>.mapM s.evaluate
  String.ofList <$> chars

#eval test.evaluate 7

def smartPassword (seed : String) (start : Nat) (length : Nat) : Option String := Id.run do
  let mut s := AntiCryptoString.new seed
  let mut step := 1
  let requiredLength := start + length - 1

  while s.length < requiredLength do
    dbg_trace s.extensions.size
    s := s.extend (step-1) (step)
    step := step + 1

  s.getStringSlice (start-1) length


#eval smartPassword "abcde" 60 8
#eval smartPassword "wfcvhqpj" 1673 16
--#eval smartPassword "abcde" (100000000000000 + 60) 8

-- The logic in AntiCryptoString.evaluate is (probably) correct, but even in this strucutre
-- it takes too long to build the entire structure

-- At this point I needed to look for hints, and found out that triangular numbers are relevant.
-- Since the string in the puzzle is constructed in a specific way, instead of scanning for the
-- correct extension, I can generate the correct extension on demand by finding the largest triangular
-- number less than an index.

-- https://math.stackexchange.com/questions/1417579/largest-triangular-number-less-than-a-given-natural-number

def triangle n := n * (n + 1) / 2

#eval triangle 6

def smallestTriangleGreaterThanOrEqual (n : Nat) : Nat × Nat :=
  let n := n.toFloat
  let kFloat := (1 + (Float.sqrt (8 * n + 1)))/2
  let k := Float.floor kFloat |>.toUInt64.toNat
  (k, triangle k)

#eval smallestTriangleGreaterThanOrEqual (8-5+1)

structure ACString where
  base : List Char

def ACString.new (s : String) : ACString :=
  ACString.mk s.toList

partial def ACString.evaluate (s : ACString) (index : Nat) : Char :=
  if h: index < s.base.length then s.base[index] else
  let n := index - s.base.length -- The index after base
  let (k, fullExtLength) := smallestTriangleGreaterThanOrEqual n

  let (referenceIndex, referenceLength) := (k-1, k)
  let keyIndex := s.base.length + fullExtLength - referenceLength -- Index where the ref begins
  let x := index - keyIndex -- Offset from the beginning of the ref
  let reducedIndex := (referenceIndex + referenceLength - 1)  - x
  s.evaluate reducedIndex

def ACString.getStringSlice (s : ACString) (start : Nat) (length : Nat) : String :=
  let chars := List.range' start length  |>.map s.evaluate
  String.ofList chars

#eval ACString.new "abcde" |>.getStringSlice (60-1) 8
#eval ACString.new "wfcvhqpj" |>.getStringSlice (1673-1) 16

#eval ACString.new "abcde" |>.getStringSlice (100000000000000+60-1) 8
#eval ACString.new "wfcvhqpj" |>.getStringSlice (100000000000000+1673-1) 16
