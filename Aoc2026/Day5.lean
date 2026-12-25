
import Std.Data.HashSet

inductive Button where
  | append (x : Nat)
  | times (x : Nat)
  | divide (x : Nat)
  | replace (x : Nat) (y : Nat)
  | octal
  | backspace
  deriving Repr, BEq, DecidableEq, Hashable

instance : ToString Button := ⟨reprStr⟩

structure FancyMicrowave where
  screen : String
  internalValue : Nat
  deriving Repr, BEq, DecidableEq, Hashable

abbrev FM := FancyMicrowave

def FancyMicrowave.new : FM :=
  ⟨"0", 0⟩

def FancyMicrowave.toNewDisplay (oldFM : FM) (newDisplay : String) : FM :=
  if newDisplay.length >= 5 then oldFM else ⟨newDisplay, newDisplay.toNat!⟩

def FancyMicrowave.press (fm : FM) (b : Button) : FM :=
  match b with
  | .append x =>
    let display := if fm.screen = "0" then s!"{x}" else fm.screen ++ s!"{x}"
    fm.toNewDisplay display
  | .times x =>
    let value := fm.internalValue * x
    let display := s!"{value}"
    fm.toNewDisplay display
  | .divide x =>
    let value := fm.internalValue / x
    let display := s!"{value}"
    fm.toNewDisplay display
  | .replace x y =>
    let display := fm.screen.replace s!"{x}" s!"{y}"
    fm.toNewDisplay display
  | .octal =>
    let octDigits := Nat.toDigits 8 fm.internalValue
    let display := String.ofList octDigits
    fm.toNewDisplay display
  | .backspace =>
    let display := fm.screen.dropEnd 1 |>.toString
    let display := if display.length == 0 then "0" else display
    fm.toNewDisplay display

def parseNat (str : String) : Except String Nat :=
  match str.toNat? with
  | some x => Except.ok x
  | none => Except.error s!"Couldn't parse {str} into a Nat"

def String.toButton (s : String) : Except String Button :=
  let chars := s.toList
  match chars with
  | '[' :: rest => match rest.reverse with
    | ']' :: insideRev =>
      let inside := insideRev.reverse
      match inside with
      | '*' :: rest => Button.times <$> parseNat (String.ofList rest)
      | '/' :: rest => Button.divide <$> parseNat (String.ofList rest)
      | inside =>
        let inside := String.ofList inside
        match inside with
        | "oct" => Except.ok Button.octal
        | "bksp" => Except.ok Button.backspace
        | _ => match inside.splitOn "->" with
          | [first, second] => Button.replace <$> parseNat first <*> parseNat second
          | _ => Button.append <$> parseNat inside
    | _ => Except.error s!"Couldn't parse {s} into a button"
  | _ => Except.error s!"Couldn't parse {s} into a button"


def String.toButtons (s : String) : Except String (List Button) :=
  let strings := s.splitOn " "
  strings.mapM String.toButton

#eval "[9] [*9] [/2] [1->9] [oct] [bksp]".toButtons

def List.choose : Nat -> List α -> List (List α)
  | 0, _ => [[]]
  | _, [] => []
  | (n+1), x :: xs =>
    let choseX := xs.choose n |>.map (x ::·)
    let notChoseX := xs.choose (n+1)
    choseX ++ notChoseX

def List.chooseWithReplacement (n : Nat) (list : List α) : List (List α) :=
  match n with
  | 0 => [[]]
  | (n+1) =>
    let appendFuncs := list.map (fun x => (x :: ·))
    -- appendFuncs <*> List.chooseWithReplacement n
    appendFuncs.flatMap (fun f => (list.chooseWithReplacement n).map f)


#eval [1,2,3].choose 2
#eval [1,2,3].chooseWithReplacement 3
#eval "[9] [*9] [/2] [1->9] [oct] [bksp]".toButtons |>.map (List.choose 3)
#eval "[9] [*9] [/2] [1->9] [oct] [bksp]".toButtons <&> List.choose 3
#eval List.choose 3 <$> "[9] [*9] [/3] [343]".toButtons

def FancyMicrowave.pressButtons (fm : FM) (buttons : List Button) : FM :=
  buttons.foldl FancyMicrowave.press fm

#eval "[9] [*9] [/2] [1->9] [oct] [bksp]".toButtons <&> List.choose 3

#eval FancyMicrowave.new.pressButtons <$> "[9] [*9] [/2] [1->9] [oct] [bksp]".toButtons

#eval ("[9] [*9] [/2] [1->9] [oct] [bksp]".toButtons <&> List.choose 3)


def testButtons := "[9] [*9] [/2] [1->9] [oct] [bksp]".toButtons
def testPress := List.map FancyMicrowave.new.pressButtons <$> ("[9] [*9] [/2] [1->9] [oct] [bksp]".toButtons <&> List.chooseWithReplacement 3)
def testSet := Std.HashSet.ofList <$> testPress
#eval testSet

def findNumsWithAtMostButtons (n : Nat) (b : List Button) : Std.HashSet Nat :=
  let allChoices := List.range (n+1) |>.flatMap b.chooseWithReplacement
  let allFMs := allChoices.map fun choice => FancyMicrowave.new.pressButtons choice
  let allValues := allFMs.map fun fm => fm.internalValue
  Std.HashSet.ofList allValues

#eval testButtons.map $ findNumsWithAtMostButtons 3
#eval (findNumsWithAtMostButtons 3 ("[9] [*9] [/2] [1->9] [oct] [bksp]".toButtons.toOption.get!)).toList.mergeSort


def day5Input := "[6] [bksp] [*8] [9] [1->9] [0->4] [/3] [*9] [oct]"
def day5p1 : Except String Nat := do
  let input ← day5Input.toButtons
  let allNums := findNumsWithAtMostButtons 3 input
  pure allNums.toArray.sum

def iterateChoicesOnSet (nums : Std.HashSet Nat) (choices : List Button) : Std.HashSet Nat := Id.run do
  -- could speed up by only iterating on elements that are newly added
  let mut newNums := Std.HashSet.emptyWithCapacity nums.size
  let oneButtonPressSequence := List.map ([·]) choices

  for num in nums do
    newNums := newNums.insert num
    let iteratedDisplay := (⟨num.repr, num⟩ : FM).pressButtons <$> oneButtonPressSequence
    for fm in iteratedDisplay do
      newNums := newNums.insert fm.internalValue

  return newNums

#eval iterateChoicesOnSet (Std.HashSet.ofList [0,3,73,45]) testButtons.toOption.get!


def day5p1i2 : Except String Nat := do
  let choices ← day5Input.toButtons
  let allNums : Std.HashSet Nat := (List.range 3).foldl (fun curNums _ => iterateChoicesOnSet curNums choices ) (Std.HashSet.ofList [0])
  pure allNums.toList.sum


def day5p2 : Except String Nat := do
  let n := 14 --increase n until output stops changing
  let choices ← day5Input.toButtons
  let allNums : Std.HashSet Nat := (List.range n).foldl (fun curNums _ => iterateChoicesOnSet curNums choices ) (Std.HashSet.ofList [0])
  pure allNums.toList.sum

#eval day5p1
#eval day5p1i2
#eval day5p2
#eval iterateChoicesOnSet (Std.HashSet.ofList [0, 9, 88, 11, 99, 4]) testButtons.toOption.get!
