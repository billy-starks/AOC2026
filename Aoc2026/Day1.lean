import Aoc2026.Util
import Std.Data.HashMap
import Init.Data.Array.Basic
import Init.Data.Vector.Basic


def freqSort
  [BEq α] [Hashable α]
  (f: (α × Nat) → (α × Nat) → Bool) (k : Nat) (list : List α) : List α :=
  let saveCounts (lastCountMap : Std.HashMap α Nat) (nextElem : α) :=
    let (oldCount, updatedCounts) := (lastCountMap.getThenInsertIfNew? nextElem 0)
    let oldCount := (oldCount.getD 0)
    updatedCounts.insert nextElem (oldCount + 1)
  let counts : Std.HashMap α Nat := List.foldl saveCounts Std.HashMap.emptyWithCapacity list
  let sorted := List.mergeSort counts.toList f
  (sorted.map (fun pair => pair.1)).take k

def mostFreq [BEq α] [Hashable α] : Nat → List α → List α  := freqSort (fun a b => a.2 >= b.2)
def leastFreq [BEq α] [Hashable α] : Nat → List α → List α  := freqSort (fun a b => a.2 <= b.2)



def day1p1 (filepath : String) : IO Nat := do
  let data ← readFile filepath
  let nums := data.splitOn "\n" |>.map String.trimAscii |>.map String.Slice.toNat!
  let mf := mostFreq 3 nums
  pure (List.prod mf)

def day1p2 (filepath : String) : IO Nat := do
  let data ← readFile filepath
  let nums := data.splitOn "\n" |>.map String.trimAscii |>.map String.Slice.toNat!
  let mf := leastFreq 3 nums
  pure (List.prod mf)



#eval day1p1 "test/day1.txt"
#eval day1p1 "input/day1.txt"

#eval day1p2 "test/day1.txt"
#eval day1p2 "input/day1.txt"
