import Tape
import TileTime
import TreeCost

/-!
Parallel stack tracks for the one-tape interpreter. Cell j contains the
symbols at depth j of all the stacks. A Boolean mark is reserved for cell
zero during a sweep. At instruction boundaries it is absent everywhere.
-/

namespace TreeTime.StackTape
open Lift GraphSlots

private def transport {α β : Type} (l : Cover α) (f : α → β) (g : β → α)
    (left : ∀ a, g (f a) = a) (right : ∀ b, f (g b) = b) : Cover β where
  xs := l.xs.map f
  nodup := List.pairwise_map.mpr (l.nodup.imp (by
    intro x y ne eq
    exact ne ((left x).symm.trans ((congrArg g eq).trans (left y)))))
  all b := List.mem_map.mpr ⟨g b,l.all _,right b⟩

private def symbols : Cover (Option Bool) :=
  ⟨[none,some false,some true],by decide,by
    intro x
    cases x with
    | none => simp
    | some b => cases b <;> simp⟩

private def columns : (n : Nat) → Cover (Fin n → Option Bool)
  | 0 => ⟨[fun i => Fin.elim0 i],by simp,fun _ => List.mem_singleton.mpr (funext (fun x => Fin.elim0 x))⟩
  | n+1 =>
    transport (cross symbols (columns n))
      (fun p => Fin.cases p.1 p.2) (fun f => (f 0,fun j => f j.succ))
      (by intro a; simp)
      (by intro f; funext i; cases i using Fin.cases <;> simp)

abbrev Column (k : Nat) := Fin (k+1) → Option Bool
abbrev Cell (k : Nat) := Column k × Bool

def cells (k : Nat) : Cover (Cell k) := cross (columns (k+1)) bits

/-- Only ready states can execute a stack instruction or signal acceptance.
Each other state remembers its track and at most one carried symbol. -/
inductive Mode (k : Nat)
  | ready
  | back
  | push (i : Fin (k+1)) (b : Bool)
  | seek (i : Fin (k+1))
  | pull (i : Fin (k+1)) (carry : Option Bool)

variable {k : Nat}

def modes (k : Nat) : Cover (Mode k) :=
  let slots := Cover.fin (k+1)
  let src := GraphSAT.combine bits (GraphSAT.combine (cross slots bits)
    (GraphSAT.combine slots (cross slots symbols)))
  transport src (fun
    | .inl false => .ready
    | .inl true => .back
    | .inr (.inl (i,b)) => .push i b
    | .inr (.inr (.inl i)) => .seek i
    | .inr (.inr (.inr (i,c))) => .pull i c)
    (fun
    | .ready => .inl false
    | .back => .inl true
    | .push i b => .inr (.inl (i,b))
    | .seek i => .inr (.inr (.inl i))
    | .pull i c => .inr (.inr (.inr (i,c))))
    (by rintro ((_ | _) | (⟨_,_⟩ | (_ | ⟨_,_⟩))) <;> rfl)
    (by intro m; cases m <;> rfl)

def set (a : Column k) (i : Fin (k+1)) (x : Option Bool) : Column k :=
  fun j => if j = i then x else a j

/-- Splice the first d columns of left onto the unmodified suffix of right. -/
def mix (left right : Nat → Column k) (d : Nat) : Nat → Column k :=
  fun j => if j < d then left j else right j

theorem mix_zero (left right : Nat → Column k) : mix left right 0 = right := by
  funext j
  simp [mix]

theorem mix_finish {left right : Nat → Column k} {d : Nat}
    (eq : ∀ j, d ≤ j → left j = right j) : mix left right d = left := by
  funext j
  unfold mix
  split
  · rfl
  · exact (eq j (by omega)).symm

theorem mix_step {left right : Nat → Column k} {d j : Nat} (ne : j ≠ d) :
    mix left right (d+1) j = mix left right d j := by
  simp only [mix]
  split <;> split <;> first | rfl | omega

end TreeTime.StackTape
