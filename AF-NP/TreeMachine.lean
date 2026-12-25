/-!
Programs on ordered binary trees. One constructor bit per node suffices
for the prefix representation. Every tree is a list along its right spine.

In a map the body sees (input, item). In a left fold the step sees
(input, (item, state)). The initial state is used unchanged. Every step
that would exceed the size of the cap returns the empty tree instead.
The list, initial state and cap are computed on the original input once.
-/
namespace TreeTime

inductive D where
  | nil
  | pair (a b : D)
  deriving DecidableEq

namespace D

@[simp] def size : D → Nat
  | .nil => 1
  | .pair a b => a.size + b.size + 1

@[simp] def fst : D → D
  | .nil => .nil
  | .pair a _ => a

@[simp] def snd : D → D
  | .nil => .nil
  | .pair _ b => b

@[simp] def list : List D → D
  | [] => .nil
  | a :: xs => .pair a (list xs)

@[simp] def items : D → List D
  | .nil => []
  | .pair a b => a :: b.items

@[simp] theorem items_list (xs : List D) : (list xs).items = xs := by
  induction xs <;> simp_all

@[simp] theorem list_items (a : D) : list a.items = a := by
  induction a <;> simp_all

@[simp] def bit : Bool → D
  | false => .nil
  | true => .pair .nil .nil

def clip (cap y : D) := if y.size ≤ cap.size then y else .nil

theorem clip_eq {cap y : D} (h : y.size ≤ cap.size) : clip cap y = y :=
  ite_eq_left h

end D

inductive Prog where
  | arg
  | nil
  | pair (a b : Prog)
  | fst (a : Prog)
  | snd (a : Prog)
  | eq (a b : Prog)
  | branch (c yes no : Prog)
  | comp (g f : Prog)
  | map (xs body : Prog)
  | fold (xs init cap step : Prog)

namespace Prog

@[simp] def eval : Prog → D → D
  | .arg, x => x
  | .nil, _ => .nil
  | .pair a b, x => .pair (a.eval x) (b.eval x)
  | .fst a, x => (a.eval x).fst
  | .snd a, x => (a.eval x).snd
  | .eq a b, x => .bit (decide (a.eval x = b.eval x))
  | .branch c yes no, x => if c.eval x = D.bit true then yes.eval x else no.eval x
  | .comp g f, x => g.eval (f.eval x)
  | .map xs body, x => .list ((xs.eval x).items.map (fun i => body.eval (.pair x i)))
  | .fold xs init cap step, x =>
    (xs.eval x).items.foldl (fun s i =>
      D.clip (cap.eval x) (step.eval (.pair x (.pair i s)))) (init.eval x)

end Prog
end TreeTime
