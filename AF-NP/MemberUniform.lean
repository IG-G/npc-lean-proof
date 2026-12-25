import MemberSAT
import CoverTime

/-! Generating the variables, clause names and all signed literals for
the raw table language. The row program reads at most one entry by a
bounded scan. It has no access to the matrix assignment. -/
namespace TreeTime
open GraphSAT GraphSlots MemberSAT

namespace TableCNF

def vkey (n : Nat) : Key (Var n) :=
  Key.unit.sum ((Key.fin n).prod ((Key.fin (n+1)).sum (Key.bits.prod (Key.fin n))))

def qkey (n : Nat) : Key (Clause n) :=
  let ids := Key.fin n
  Key.bits.sum ((Key.bits.prod ids).sum ((ids.prod ids).sum
    (Key.pos.prod (ids.prod (ids.prod ids)))))

def encode (c : List Nat) : CNF where
  V := Var c.length
  Q := Clause c.length
  v := vkey c.length
  q := qkey c.length
  vars := vars c.length
  clauses := clauses c.length
  f := formula c

variable {X : Type} {e : X → D} {c : X → List Nat}

theorem size (h : P e (fun x => D.table (c x))) :
    P e (fun x => D.num (c x).length) :=
  (P.length (xs := fun x => (c x).map D.num) h).cast (fun _ => by simp)

theorem atIndex (h : P e (fun x => D.table (c x))) (i : ∀ x, Fin (c x).length)
    (hi : P e (fun x => D.num (i x).val)) :
    P e (fun x => D.num ((c x)[(i x).val])) := by
  refine (P.read (xs := fun x => (c x).map D.num) h hi
    (fun x => by simp)).cast ?_
  intro x
  rw [List.getElem_map]

private theorem diff {a b : X → Nat}
    (h : P e (fun x => D.num (a x))) (k : P e (fun x => D.num (b x))) :
    P e (fun x => D.bit (decide (a x ≠ b x))) := by
  refine ((h.eq k).cond (P.const e (.bit false)) (P.const e (.bit true))).cast ?_
  intro x
  by_cases he : a x = b x
  · simp [he]
  · have ne : D.num (a x) ≠ D.num (b x) := fun eq => he (D.num_inj eq)
    simp [he,ne]

private theorem predecessor (hc : P e (fun x => D.table (c x))) (j : ∀ x, Fin (c x).length)
    (hj : P e (fun x => D.num (j x).val)) :
    P e (fun x => D.num (Lift.physical (j x)).val) := by
  refine (hj.isZero.cond (size hc).pred hj.pred).cast ?_
  intro x
  simp [Lift.physical]
  split <;> rfl

-- The two shape tags distinguish prefixes from either of the two matrices.
private theorem seenCode {a b : X → Nat}
    (h : P e (fun x => D.num (a x))) (k : P e (fun x => D.num (b x))) :
    P e (fun x => .pair (.bit true) (.pair (.num (a x)) (.pair (.bit false) (.num (b x))))) :=
  (P.const _ (.bit true)).pair (h.pair ((P.const _ (.bit false)).pair k))

private theorem cell (t : Bool) {a b : X → Nat}
    (h : P e (fun x => D.num (a x))) (k : P e (fun x => D.num (b x))) :
    P e (fun x => .pair (.bit true) (.pair (.num (a x))
      (.pair (.bit true) (.pair (.bit t) (.num (b x)))))) :=
  (P.const _ (.bit true)).pair (h.pair
    ((P.const _ (.bit true)).pair ((P.const _ (.bit t)).pair k)))

private theorem triple {a b d : X → D} (h : P e a) (k : P e b) (l : P e d) :
    P e (fun x => .pair (a x) (.pair (b x) (d x))) := h.pair (k.pair l)

private theorem repeated {a : X → D} (h : P e a) :
    P e (fun x => .pair (a x) (.pair (a x) (a x))) := triple h h h

private abbrev Family := List Nat → Type

private def Rows {A : Family} (k : ∀ c, Key (A c)) (f : ∀ c, A c → D) :=
  P (fun z : Sigma A => D.pair (.table z.1) (k z.1 z.2)) (fun z => f z.1 z.2)

private theorem rows {A : Family} {k : ∀ c, Key (A c)} {f : ∀ c, A c → D}
    (h : ∀ {Y : Type} (r : Y → List Nat) (u : Y → D) (i : ∀ y, A (r y)),
      P u (fun y => D.table (r y)) → P u (fun y => k (r y) (i y)) →
      P u (fun y => f (r y) (i y))) : Rows k f := by
  let src (z : Sigma A) := D.pair (.table z.1) (k z.1 z.2)
  exact h Sigma.fst src Sigma.snd (P.arg src).fst (P.arg src).snd

private theorem sumRows {A B : Family} (a : ∀ c, Key (A c)) (b : ∀ c, Key (B c))
    {f : ∀ c, A c ⊕ B c → D} (l : Rows a (fun c i => f c (.inl i)))
    (r : Rows b (fun c i => f c (.inr i))) : Rows (fun c => (a c).sum (b c)) f := by
  obtain ⟨p,hp⟩ := l
  obtain ⟨q,hq⟩ := r
  let raw := Prog.pair (.fst .arg) (.snd (.snd .arg))
  refine ⟨.branch (.fst (.snd .arg)) (.comp q raw) (.comp p raw),?_⟩
  rintro ⟨c,i|i⟩
  · simpa [raw,Key.sum] using hp ⟨c,i⟩
  · simpa [raw,Key.sum] using hq ⟨c,i⟩


private theorem onPos {p : X → Pos} (v : X → Pos → D)
    (h : P e (fun x => Key.pos (p x))) (s : ∀ j, P e (fun x => v x j)) :
    P e (fun x => v x (p x)) := by
  refine ((h.eq (P.const _ (Key.pos .left))).cond (s .left)
    ((h.eq (P.const _ (Key.pos .mid))).cond (s .mid) (s .right))).cast ?_
  intro x
  cases p x <;> simp [Key.pos,three]

private def output (c : List Nat) (i : Clause c.length) : D := (encode c).row i

private theorem fixed : Rows (A := fun _ => Bool) (fun _ => Key.bits)
    (fun c b => output c (.inl b)) := by
  apply rows
  intro Y r u b h hb
  refine P.boolCases (v := fun y j => output (r y) (.inl j)) hb ?_
  intro j
  cases j
  · exact repeated (P.const _ (.pair (.pair .nil .nil) (.bit false)))
  · exact repeated ((P.const _ (.pair .nil .nil)).pair (size h).isZero)

private theorem boundary : Rows (A := fun c => Bool × Fin c.length)
    (fun c => Key.bits.prod (Key.fin c.length))
    (fun c i => output c (.inr (.inl i))) := by
  apply rows
  intro Y r u i h hi
  have b : P u (fun y => D.bit (i y).1) := hi.fst
  have t : P u (fun y => D.num (i y).2.val) := hi.snd
  refine P.boolCases (v := fun y j => output (r y) (.inr (.inl (j,(i y).2)))) b ?_
  intro j
  cases j
  · exact repeated ((seenCode t (P.const _ (D.num 0))).pair (P.const _ (.bit true)))
  · exact repeated ((seenCode t (size h)).pair (P.const _ (.bit false)))

private theorem step : Rows (A := fun c => Fin c.length × Fin c.length)
    (fun c => (Key.fin c.length).prod (Key.fin c.length))
    (fun c i => output c (.inr (.inr (.inl i)))) := by
  apply rows
  intro Y r u z _ hz
  have i : P u (fun y => D.num (z y).1.val) := hz.fst
  have j : P u (fun y => D.num (z y).2.val) := hz.snd
  exact triple ((seenCode i j.succ).pair (P.const _ (.bit true)))
    ((seenCode i j).pair (P.const _ (.bit false)))
    ((cell false i j).pair (P.const _ (.bit false)))

private theorem matrices : Rows (A := fun c =>
      Pos × Fin c.length × Fin c.length × Fin c.length)
    (fun c => Key.pos.prod ((Key.fin c.length).prod
      ((Key.fin c.length).prod (Key.fin c.length))))
    (fun c i => output c (.inr (.inr (.inr i)))) := by
  apply rows
  intro Y r u z h hz
  have p : P u (fun y => Key.pos (z y).1) := hz.fst
  have i : P u (fun y => D.num (z y).2.1.val) := hz.snd.fst
  have j : P u (fun y => D.num (z y).2.2.1.val) := hz.snd.snd.fst
  have k : P u (fun y => D.num (z y).2.2.2.val) := hz.snd.snd.snd
  refine onPos (fun y t => output (r y) (.inr (.inr (.inr (t,(z y).2))))) p ?_
  intro t
  cases t with
  | left =>
    have ne : P u (fun y => D.bit (decide ((z y).2.1 ≠ (z y).2.2.1))) := by
      refine (diff i j).cast ?_
      intro y
      simp only [Fin.ext_iff,ne_eq]
    exact triple ((cell false i k).pair (P.const _ (.bit true)))
      ((cell false j k).pair (P.const _ (.bit true)))
      ((P.const _ (.pair .nil .nil)).pair ne)
  | mid =>
    exact triple ((cell false i j).pair (P.const _ (.bit true)))
      ((cell false j k).pair (P.const _ (.bit true)))
      ((cell true i k).pair (P.const _ (.bit false)))
  | right =>
    have b := predecessor h (fun y => (z y).2.2.1) j
    have v := atIndex h (fun y => (z y).2.1) i
    exact triple ((cell false i j).pair (P.const _ (.bit true)))
      ((cell true b k).pair (P.const _ (.bit true)))
      ((P.const _ (.pair .nil .nil)).pair (diff v k))

private theorem allRows : Rows (A := fun c => Clause c.length)
    (fun c => qkey c.length) output := by
  unfold qkey
  refine sumRows _ _ fixed ?_
  refine sumRows _ _ boundary ?_
  exact sumRows _ _ step matrices


private theorem varsCode : P D.table
    (fun c => (vkey c.length).pack (vars c.length).xs) := by
  have n := size (c := id) (P.arg D.table)
  refine P.combine _ _ _ _ (P.const _ _) ?_
  refine P.cross _ _ _ _ n.range ?_
  refine P.combine _ _ _ _ n.succ.range ?_
  exact P.cross _ _ _ _ (P.const _ _) n.range

private theorem clausesCode : P D.table
    (fun c => (qkey c.length).pack (clauses c.length).xs) := by
  have n := (size (c := id) (P.arg D.table)).range
  refine P.combine _ _ _ _ (P.const _ _) ?_
  refine P.combine _ _ _ _ (P.cross _ _ _ _ (P.const _ _) n) ?_
  refine P.combine _ _ _ _ (P.cross _ _ _ _ n n) ?_
  refine P.cross _ _ _ _ (P.const _ _) ?_
  exact P.cross _ _ _ _ n (P.cross _ _ _ _ n n)

theorem uniform : P D.table (fun c => (encode c).code) := by
  refine varsCode.pair (P.tab (fun c : List Nat => qkey c.length)
    (fun c : List Nat => clauses c.length)
    output clausesCode ?_)
  intro Y r u i h hi
  exact P.pull allRows (fun y => ⟨r y,i y⟩) (h.pair hi)

end TableCNF

theorem table_formula : ∃ f : List Nat → CNF, P D.table (fun c => (f c).code) ∧
    ∀ c, Reduction.Member c ↔ GraphSAT.Sat (f c).f :=
  ⟨TableCNF.encode,TableCNF.uniform,MemberSAT.correct⟩

#print axioms TableCNF.uniform
#print axioms table_formula
end TreeTime
