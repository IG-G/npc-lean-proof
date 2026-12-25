import StackCore
namespace TreeTime.Stack

abbrev Store := Nat → Bits
def empty : Store := fun _ => []
def cons (x : Bits) (s : Store) : Store
  | 0 => x
  | i+1 => s i
scoped infixr:67 " ::: " => cons
def put (s : Store) (i : Nat) (a : Bits) : Store := fun j => if j = i then a else s j

inductive Cmd where
  | skip
  | push (i : Nat) (b : Bool)
  | pop (i : Nat)
  | seq (a b : Cmd)
  | cond (i : Nat) (o : Option Bool) (a b : Cmd)
  | loop (i : Nat) (o : Option Bool) (a : Cmd)
  | choice (a b : Cmd)

scoped infixr:55 " ;; " => Cmd.seq

def Cmd.Det : Cmd → Prop
  | .seq a b | .cond _ _ a b => a.Det ∧ b.Det
  | .loop _ _ a => a.Det
  | .choice _ _ => False
  | _ => True

inductive Exec : Cmd → Store → Store → Nat → Prop where
  | skip (s) : Exec .skip s s 1
  | push (i b s) : Exec (.push i b) s (put s i (b :: s i)) 1
  | pop (i s) : Exec (.pop i) s (put s i (s i).tail) 1
  | seq {a b s u t m n} (left : Exec a s u m) (right : Exec b u t n) :
      Exec (.seq a b) s t (m+n)
  | yes {i o a b} {s : Store} {t n} (h : (s i).head? = o) (step : Exec a s t n) :
      Exec (.cond i o a b) s t (n+1)
  | no {i o a b} {s : Store} {t n} (h : (s i).head? ≠ o) (step : Exec b s t n) :
      Exec (.cond i o a b) s t (n+1)
  | done {i o a} {s : Store} (h : (s i).head? = o) : Exec (.loop i o a) s s 1
  | more {i o a} {s : Store} {u t m n} (h : (s i).head? ≠ o) (body : Exec a s u m)
      (rest : Exec (.loop i o a) u t n) : Exec (.loop i o a) s t (m+n+1)
  | left {a b s t n} (step : Exec a s t n) : Exec (.choice a b) s t (n+1)
  | right {a b s t n} (step : Exec b s t n) : Exec (.choice a b) s t (n+1)

def Run (c : Cmd) (s t : Store) (n : Nat) := ∃ k, Exec c s t k ∧ k ≤ n

end TreeTime.Stack
