import BitComplexity

/-! Executable boundary checks for the two interpreters. -/
namespace TreeTime.Examples

private def agrees (p : Prog) (d : D) : Bool :=
  let v := BitRun.run p d.bits
  v.1 == (p.eval d).bits && decide (v.2 ≤ 32*p.cost d)

private def examples : List Prog :=
  [.arg, .nil, .pair .arg .nil, .fst .arg, .snd .arg,
   .eq .arg .nil, .branch (.eq .arg .nil) .arg (.fst .arg),
   .comp (.fst .arg) (.pair .arg .arg), .map .arg (.snd .arg),
   .fold .arg .nil .nil (.pair .arg .arg),
   .fold .arg .nil .arg (.pair (.fst (.snd .arg)) (.snd (.snd .arg)))]

#guard examples.all (fun p =>
  [D.nil,D.bit true,D.table [2,0,1],word [true,true,false]].all (agrees p))
#guard (translate .arg [true,false,true]).1 == [true,false,true]
#guard (check (.eq .arg .arg) [] [false]).1
#guard !(check (.eq .arg .arg) [] []).1
#guard !(check (.eq .arg .arg) [] [false,false]).1
#guard !(check (.eq .arg .arg) [] [true,false]).1
#guard !(check .nil [] [true,false,false]).1

private def exampleMachine : TapeMachine Bool Bool where
  states := GraphSlots.bits
  alphabet := GraphSlots.bits
  start := false
  blank := false
  input := id
  step _ b choice := ⟨b && choice,b,.right⟩
  accept := id

#guard !(exampleMachine.run [true] (fun _ => true) 0).state
#guard (exampleMachine.run [true] (fun _ => true) 1).state
#guard !(exampleMachine.run [true] (fun _ => false) 1).state
#guard !(exampleMachine.run [true] (fun _ => true) 2).state
#guard (exampleMachine.stop.run [true] (fun _ => true) 2).state
end TreeTime.Examples
