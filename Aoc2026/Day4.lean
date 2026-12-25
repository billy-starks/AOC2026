import Aoc2026.Util

def l := [1,2,3,4,5]

#eval (l.take 3, l.drop 3)

def List.splitOut (l : List α) (n : Nat) : (List α × List α) :=
  (l.take n, l.drop n)

#eval l.splitOut 2

def List.chunk (l : List α) (n : Nat) : List (List α) :=
  match n with
    | 0 => []
    | (k+1) => match h: l.splitOut (k+1) with
      | ([], _) => []
      | ((f :: fs), []) => [(f :: fs)]
      | ((f :: fs), rest) => (f :: fs) :: (rest.chunk (k+1))
  termination_by l.length
  decreasing_by
    simp [List.splitOut] at h
    obtain ⟨h1, h2⟩ := h
    have h3 := List.take_append_drop (k+1) l
    rw [h1, h2] at h3
    rw [← h3]
    simp
    omega

#eval ([12, 1,2,3,4,5,6,7,8,9,0,1,2,3,4,5] : List Nat).chunk 5

def String.chunk (s : String) (n : Nat) : List String :=
  s.toList |>.chunk n |>.map String.ofList

def Option.appendOpt (o : Option (List Char)) (c : Char) : Option (List Char) :=
  o.map (fun s => c :: s)

def resolveInstToBarcodeStep (inst : String) (barcode : String) : Option String :=
  let rec helper : List Char -> List Char -> Option (List Char)
    | [], _ => some []
    | inst, [] => some inst
    | (x :: xs), (y :: ys) => if y == '?' then
      some x >>= (helper xs ys).appendOpt else
      if x == '?' then
        some y >>= (helper xs ys).appendOpt else
        if x == y then some x >>= (helper xs ys).appendOpt else none
  helper inst.toList barcode.toList |>.map String.ofList

#eval resolveInstToBarcodeStep "a??" "?b?"

def resolveInstToBarcode (inst : String) (barcode : String) : Option String :=
  let n := inst.length
  let barcodeChunks := barcode.chunk n
  let foldResolve := fun optInst bChunk => do
    let inst ← optInst
    resolveInstToBarcodeStep inst bChunk
  barcodeChunks.foldl foldResolve (some inst)

def getMinInst (barcode : String) : Option String :=
  let rec helper (n : Nat) (s : String) : Option String :=
    if  n > s.length then
      none
    else
      match resolveInstToBarcode (barcode.take n |> String.Slice.toString) barcode with
        | some inst => some inst
        | none => helper (n+1) s
  termination_by s.length + 1 - n
  helper 1 barcode

#eval resolveInstToBarcode "o" "o??v???y"
#eval resolveInstToBarcode "o?" "o??v???y"
#eval resolveInstToBarcode "o??" "o??v???y"
#eval resolveInstToBarcode "o??v" "o??v???y"
#eval resolveInstToBarcode "o??v?" "o??v???y"
#eval resolveInstToBarcode "o??v??" "o??v???y"
#eval resolveInstToBarcode "o??v???" "o??v???y"
#eval resolveInstToBarcode "o??v???y" "o??v???y"

#eval getMinInst "o??v???y"
#eval getMinInst "??bg?v??"
#eval getMinInst "??b?????"
#eval getMinInst "???"

def day4p1 : IO Nat := do
  let data ← readTrimmedLines "input/day4.txt"
  let minInsts := data.map getMinInst
  let minLengths ← minInsts.mapM fun
    | some x => pure (String.length x)
    | none => throw (IO.userError "Failed to find min inst for all barcodes")
  pure minLengths.sum

#eval day4p1

#eval getMinInst "rro???g?g?????r???????g???yy?v?o???vb?g???y??v?or????r?o????????r??v?r"

def day4p2 : IO Nat := do
  let data ← readTrimmedLinesIntoString "input/day4.txt"
  let data := data.splitOn "\n" |> String.join
  let minInsts := getMinInst data
  match minInsts with
  | none => throw (.userError "Failed to find min inst")
  | some x => pure (x.length)

#eval day4p2
