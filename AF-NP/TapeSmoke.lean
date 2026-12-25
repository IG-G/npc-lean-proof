import TapeTotal

/-! Small tests of the composed finite-control and one-tape compilers.
Run ordinary commands and observe actual tape transitions. -/
namespace TreeTime.Stack.Examples

private def inspect (c : Cmd) (all : Bool) (w : Bits) (b : Bool) (n : Nat) (out : Bits) :=
  let k := Control.bound c
  let m := (Control.build k c).close all
  let tape := StackTape.machine m
  let x := tape.run w (fun _ => b) n
  let y := tape.initial out
  let clean := (List.range (out.length + w.length + 3)).all fun i =>
    (x.tape i).2 == (y.tape i).2 &&
    (List.finRange (k+1)).all fun j => (x.tape i).1 j == (y.tape i).1 j
  (StackTape.halted m x.state, tape.accept x.state, x.head == 0 && clean)

-- An empty pop takes two transitions. One further transition reports the answer.
#guard inspect (.pop 0) true [] false 2 [] == (false,false,true)
#guard inspect (.pop 0) true [] false 3 [] == (true,true,true)

-- Push at height two, pop at height three and report. Check the exact
-- boundary, the absence of scratch data and stability after halting.
private def restore := Cmd.seq (.push 0 false) (.pop 0)
#guard inspect restore true [false,true] false 15 [false,true] == (false,false,true)
#guard inspect restore true [false,true] false 16 [false,true] == (true,true,true)
#guard inspect restore true [false,true] true 20 [false,true] == (true,true,true)

-- A nonempty scratch track must also be restored.
private def nested := Cmd.seq (.push 1 true) (.seq (.push 0 false) (.pop 1))
#guard inspect nested true [true] true 13 [false,true] == (true,true,true)

-- Both branches stop, but only one accepts.
private def coin := Cmd.choice (.push 0 true) (.push 0 false)
#guard inspect coin false [] true 5 [true] == (true,true,true)
#guard inspect coin false [] false 5 [false] == (true,false,true)
#guard inspect coin false [] false 8 [false] == (true,false,true)

-- A loop may take no iterations or erase an entire input.
#guard inspect clear true [] false 2 [] == (true,true,true)
#guard inspect clear true [true,false,true] false 23 [] == (true,true,true)

end TreeTime.Stack.Examples
