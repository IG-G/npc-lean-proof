import Uniform
import GraphSAT

/-! Explicit names, positive or negative literals, and three entries per clause. -/
namespace TreeTime
open GraphSAT
def Key.pos : Key Pos where
  code := three .nil (.pair .nil .nil) (.pair .nil (.pair .nil .nil))
  inj := by intro i j h; cases i <;> cases j <;> simp [three] at *

theorem P.posCases {X : Type} {e : X → D} {p : X → Pos} (v : X → Pos → D)
    (h : P e (fun x => Key.pos (p x))) (s : ∀ j, P e (fun x => v x j)) :
    P e (fun x => v x (p x)) := by
  refine ((h.eq (P.const _ (Key.pos .left))).cond (s .left)
    ((h.eq (P.const _ (Key.pos .mid))).cond (s .mid) (s .right))).cast ?_
  intro x
  cases p x <;> simp [Key.pos,three]

structure CNF where
  V : Type
  Q : Type
  v : Key V
  q : Key Q
  vars : Lift.Cover V
  clauses : Lift.Cover Q
  f : Formula V Q

namespace CNF
def lit (a : CNF) (i : a.Q) (j : Pos) := (a.v.prod Key.bits) (a.f i j)
def row (a : CNF) (i : a.Q) :=
  D.pair (a.lit i .left) (.pair (a.lit i .mid) (a.lit i .right))
def code (a : CNF) :=
  D.pair (a.v.pack a.vars.xs) (a.q.tab a.clauses.xs a.row)
end CNF
end TreeTime
