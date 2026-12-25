import CountSize
import MachineTime

/-! A binary certificate is the initial segment of the tape.
Reading the word backwards reveals its length, its bits and then
the exact certificate. No extra choices are counted. -/
namespace Count
open TreeTime TreeTime.TapeMachine

def frame (w z : List Bool) := z ++ (w.reverse ++ (false :: List.replicate w.length true))

variable {S A : Type} (m : TapeMachine S A)

def Certs (w : List Bool) (b t : Nat) :=
  {z : Fin b → Bool // m.accept (m.run (frame w (List.ofFn z)) (fun _ => false) t).state = true}

variable [DecidableEq S] [DecidableEq A]

def queryGrid (w : List Bool) (b t : Nat) : Grid (Port S A) where
  V := Fin b ⊕ Name S A t
  Q := Site t
  v := (Key.fin b).sum (m.square t (frame w (List.replicate b false))).v
  q := (m.square t (frame w (List.replicate b false))).q
  vs := GraphSAT.combine (Lift.Cover.fin b) (m.square t (frame w (List.replicate b false))).vs
  qs := (m.square t (frame w (List.replicate b false))).qs
  arg s j :=
    let old := Sum.map Sum.inr id (probe (frame w (List.replicate b false)) s j)
    match j with
    | .bit => if h : s.2.val < b then .inl (.inl ⟨s.2.val,h⟩) else old
    | _ => old

def strict (a : Port S A → Bool) := m.legal a ∧ a .choice = false

end Count
