import TileTime
import TreeCost

/-! A one-tape nondeterministic machine. States and tape alphabet are
arbitrary fixed finite types. The input starts at cell zero, the head
cannot move left of zero, and the tape is unbounded to the right.
A Boolean choice at each step permits binary branching. -/
namespace TreeTime

inductive Direction where
  | left | stay | right
  deriving DecidableEq

structure Action (S A : Type) where
  state : S
  write : A
  move : Direction

structure TapeMachine (S A : Type) where
  states : Lift.Cover S
  alphabet : Lift.Cover A
  start : S
  blank : A
  input : Bool → A
  step : S → A → Bool → Action S A
  accept : S → Bool

namespace TapeMachine
open Direction
variable {S A : Type} (m : TapeMachine S A)

structure Config (S A : Type) where
  head : Nat
  state : S
  tape : Nat → A

def position (i : Nat) : Direction → Nat
  | left => i - 1
  | stay => i
  | right => i + 1

def initial (w : List Bool) : Config S A where
  head := 0
  state := m.start
  tape j := if h : j < w.length then m.input w[j] else m.blank

def advance (c : Config S A) (b : Bool) : Config S A :=
  let d := m.step c.state (c.tape c.head) b
  ⟨position c.head d.move,d.state,fun j => if j = c.head then d.write else c.tape j⟩

def run (w : List Bool) (z : Nat → Bool) : Nat → Config S A
  | 0 => m.initial w
  | t+1 => m.advance (run w z t) (z t)

theorem head_le (w : List Bool) (z : Nat → Bool) (t : Nat) :
    (m.run w z t).head ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [run,advance]
    simp only [position]
    split <;> omega

/-- Acceptance by a clock allows any earlier accepting time. -/
def Accepts (w : List Bool) (T : Nat) :=
  ∃ (z : Nat → Bool) (t : Nat), t ≤ T ∧ m.accept (m.run w z t).state = true

def At (w : List Bool) (T : Nat) :=
  ∃ z : Nat → Bool, m.accept (m.run w z T).state = true

/-- Make accepting states absorbing before testing the final row. -/
def stop : TapeMachine S A :=
  { m with step := fun s a b => if m.accept s then ⟨s,a,stay⟩ else m.step s a b }

theorem stop_iff (w : List Bool) (T : Nat) : m.Accepts w T ↔ m.stop.At w T := by
  have inv (z : Nat → Bool) (u : Nat) :
      (m.accept (m.stop.run w z u).state = true ↔
        ∃ t, t ≤ u ∧ m.accept (m.run w z t).state = true) ∧
      (m.accept (m.stop.run w z u).state = false → m.stop.run w z u = m.run w z u) := by
    induction u with
    | zero => simp [run,initial,stop]
    | succ u ih =>
      cases h : m.accept (m.stop.run w z u).state with
      | true =>
        have ok : m.accept (m.stop.run w z (u+1)).state = true := by
          rw [run,advance]
          have step (a : A) (b : Bool) :
              m.stop.step (m.stop.run w z u).state a b =
                ⟨(m.stop.run w z u).state,a,stay⟩ := ite_eq_left h
          rw [step]; exact h
        obtain ⟨t,le,yes⟩ := ih.1.mp h
        exact ⟨⟨fun _ => ⟨t,by omega,yes⟩,fun _ => ok⟩,fun n => by rw [ok] at n; contradiction⟩
      | false =>
        have eq : m.stop.run w z (u+1) = m.run w z (u+1) := by
          rw [run,run,← ih.2 h]
          unfold advance
          have step (a : A) (b : Bool) :
              m.stop.step (m.stop.run w z u).state a b = m.step (m.stop.run w z u).state a b :=
            ite_eq_right (by simp [h])
          rw [step]
        refine ⟨?_,fun _ => eq⟩
        rw [eq]
        constructor
        · exact fun h => ⟨u+1,Nat.le_refl _,h⟩
        · rintro ⟨t,le,yes⟩
          by_cases lt : t ≤ u
          · have := ih.1.mpr ⟨t,lt,yes⟩
            rw [h] at this
            contradiction
          · rwa [show u+1 = t by omega]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z,(inv z T).1.mpr h⟩
  · rintro ⟨z,h⟩
    exact ⟨z,(inv z T).1.mp h⟩

abbrev Cell (S A : Type) := A × (Unit ⊕ S)

def cell (c : Config S A) (j : Nat) : Cell S A :=
  (c.tape j, if j = c.head then .inr c.state else .inl ())

def toward (b : Bool) (d : Direction) (s : Cell S A) : Unit ⊕ S :=
  match s.2 with
  | .inl _ => .inl ()
  | .inr q =>
    let a := m.step q s.1 b
    if a.move = d then .inr a.state else .inl ()

/-- The new content and head marker use only a three-cell neighbourhood.
Missing neighbours at an edge of the rectangle are replaced by the
central cell. This changes no update for a head inside the rectangle. -/
def update (b zero : Bool) (l c r : Cell S A) : Cell S A :=
  match c.2 with
  | .inr q =>
    let a := m.step q c.1 b
    let remains := a.move = stay ∨ (a.move = left ∧ zero = true)
    (a.write,if remains then .inr a.state else .inl ())
  | .inl _ =>
    (c.1,match m.toward b right l with
    | .inr q => .inr q
    | .inl _ => m.toward b left r)

theorem update_cell (c : Config S A) (b : Bool) (j N : Nat) (lt : j < N) (head : c.head < N) :
    m.update b (decide (j = 0)) (cell c (j-1)) (cell c j)
      (cell c (if j+1 < N then j+1 else j)) = cell (m.advance c b) j := by
  by_cases eq : j = c.head
  · subst j
    cases motion : (m.step c.state (c.tape c.head) b).move <;>
      simp [advance,cell,update,motion,position]
    split <;> split <;> first | rfl | omega
  by_cases l : j-1 = c.head
  · have r : (if j+1 < N then j+1 else j) ≠ c.head := by split <;> omega
    cases motion : (m.step c.state (c.tape c.head) b).move <;>
      simp [advance,cell,update,toward,motion,position,eq,l,r] <;> omega
  by_cases r : (if j+1 < N then j+1 else j) = c.head
  · have rr : j+1 = c.head := by split at r <;> omega
    cases motion : (m.step c.state (c.tape c.head) b).move <;>
      simp [advance,cell,update,toward,motion,position,eq,l,r] <;> omega
  have rr : j+1 ≠ c.head := by split at r <;> omega
  cases motion : (m.step c.state (c.tape c.head) b).move <;>
    simp [advance,cell,update,toward,motion,position,eq,l,r] <;> omega

#print axioms head_le
#print axioms stop_iff
#print axioms update_cell
end TapeMachine
end TreeTime
