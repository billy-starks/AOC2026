def readFile (filename: String) :=
  IO.FS.readFile filename


def readTrimmedLines (filename : String) := do
  let data ← IO.FS.readFile filename
  let lines := data.splitOn "\n"
  let trimmed := lines.map String.trimAscii |>.map String.Slice.toString
  return trimmed

def readTrimmedLinesIntoString (filename : String) := do
  let trimmed ← readTrimmedLines filename
  return String.intercalate "\n" trimmed

def List.splitOut (l : List α) (n : Nat) : (List α × List α) :=
  (l.take n, l.drop n)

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
