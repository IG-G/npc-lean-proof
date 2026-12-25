import PortKey

/-! Generating the graph table, including the vertex of each of the four
directed occurrences of every edge, from the printed three-literal rows. -/
namespace TreeTime
open GraphSAT GraphSlots

variable {X : Type} {e : X → D}

namespace P

/-- A common context and one tagged argument from a family of types. -/
def Each (e : X → D) {A : X → Type} (k : ∀ x, Key (A x)) (f : ∀ x, A x → D) :=
  P (fun z : Sigma A => D.pair (e z.1) (k z.1 z.2)) (fun z => f z.1 z.2)

namespace Each

variable {A B : X → Type}

theorem intro {k : ∀ x, Key (A x)} {f : ∀ x, A x → D}
    (h : ∀ {Y : Type} (r : Y → X) (u : Y → D) (i : ∀ y, A (r y)),
      P u (fun y => e (r y)) → P u (fun y => k (r y) (i y)) →
      P u (fun y => f (r y) (i y))) : Each e k f := by
  let src (z : Sigma A) := D.pair (e z.1) (k z.1 z.2)
  exact h Sigma.fst src Sigma.snd (P.arg src).fst (P.arg src).snd

theorem call {k : ∀ x, Key (A x)} {f : ∀ x, A x → D} (h : Each e k f)
    {Y : Type} (r : Y → X) {u : Y → D} (i : ∀ y, A (r y))
    (hr : P u (fun y => e (r y))) (hi : P u (fun y => k (r y) (i y))) :
    P u (fun y => f (r y) (i y)) :=
  P.pull h (fun y => ⟨r y,i y⟩) (hr.pair hi)

theorem sum (a : ∀ x, Key (A x)) (b : ∀ x, Key (B x))
    {f : ∀ x, A x ⊕ B x → D} (l : Each e a (fun x i => f x (.inl i)))
    (r : Each e b (fun x i => f x (.inr i))) : Each e (fun x => (a x).sum (b x)) f := by
  obtain ⟨p,hp⟩ := l
  obtain ⟨q,hq⟩ := r
  let raw := Prog.pair (.fst .arg) (.snd (.snd .arg))
  refine ⟨.branch (.fst (.snd .arg)) (.comp q raw) (.comp p raw),?_⟩
  rintro ⟨x,i|i⟩
  · simpa [raw,Key.sum] using hp ⟨x,i⟩
  · simpa [raw,Key.sum] using hq ⟨x,i⟩

end Each

theorem posCases {p : X → Pos} (v : X → Pos → D)
    (h : P e (fun x => Key.pos (p x))) (s : ∀ j, P e (fun x => v x j)) :
    P e (fun x => v x (p x)) := by
  refine ((h.eq (P.const _ (Key.pos .left))).cond (s .left)
    ((h.eq (P.const _ (Key.pos .mid))).cond (s .mid) (s .right))).cast ?_
  intro x
  cases p x <;> simp [Key.pos,three]

theorem tag {a : X → D} (h : P e a) (b : Bool) :
    P e (fun x => D.pair (.bit b) (a x)) := (P.const e (.bit b)).pair h

theorem bitNot {t : X → Bool} (h : P e (fun x => D.bit (t x))) :
    P e (fun x => D.bit (!(t x))) :=
  (h.eq (P.const _ (.bit false))).cast (fun x => by cases t x <;> rfl)

theorem bitXor {t u : X → Bool} (h : P e (fun x => D.bit (t x)))
    (k : P e (fun x => D.bit (u x))) : P e (fun x => D.bit (t x ^^ u x)) :=
  (h.cond k.bitNot k).cast (fun x => by cases t x <;> cases u x <;> rfl)

end P

namespace CNF

def names (a : CNF) := a.v.sum a.q
def testKey (a : CNF) := a.q.prod Key.bits
def vertexKey (a : CNF) := Key.pos.sum ((a.names.prod Key.bits).sum (a.testKey.prod Key.pos))
def edgeKey (a : CNF) :=
  Key.pos.sum ((a.names.prod Key.pos).sum ((a.testKey.prod Key.pos).prod Key.bits))

def graph (a : CNF) : Graph :=
  ⟨_,_,a.edgeKey,a.vertexKey,edges a.vars a.clauses,GraphSAT.graph a.f⟩

variable (f : X → CNF)

private theorem namesList : P (code ∘ f)
    (fun x => (f x).names.pack (combine (f x).vars (f x).clauses).xs) := by
  refine P.combine _ _ _ _ (P.arg _).fst ?_
  exact P.keys (fun x => (f x).q) (fun x => (f x).clauses) (fun x => (f x).row) (P.arg _).snd

private theorem testsList : P (code ∘ f)
    (fun x => (f x).testKey.pack (cross (f x).clauses bits).xs) := by
  refine P.cross _ _ _ _ ?_ (P.const _ _)
  exact P.keys (fun x => (f x).q) (fun x => (f x).clauses) (fun x => (f x).row) (P.arg _).snd

private theorem edgeList : P (code ∘ f)
    (fun x => (f x).graph.edge.pack (f x).graph.l.xs) := by
  refine P.combine _ _ _ _ (P.const _ _) ?_
  refine P.combine _ _ _ _ (P.cross _ _ _ _ (namesList f) (P.const _ _)) ?_
  exact P.cross _ _ _ _ (P.cross _ _ _ _ (testsList f) (P.const _ _)) (P.const _ _)

private def endpoint (b : Bool) (a : CNF) (d : Edge a.V a.Q) :=
  a.vertexKey (GraphSAT.graph a.f d b)

private theorem tests (b : Bool) : P.Each (code ∘ f) (A := fun x => (Test (f x).Q × Pos) × Bool)
    (fun x => ((f x).testKey.prod Key.pos).prod Key.bits)
    (fun x j => endpoint b (f x) (.inr (.inr j))) := by
  apply P.Each.intro
  intro Y r u z hu hz
  let q (y : Y) := (z y).1.1.1
  let j (y : Y) := (z y).1.1.2
  have hq : P u (fun y => (f (r y)).q (q y)) := hz.fst.fst.fst
  have hj : P u (fun y => D.bit (j y)) := hz.fst.fst.snd
  have hp : P u (fun y => Key.pos (z y).1.2) := hz.fst.snd
  have ht : P u (fun y => D.bit (z y).2) := hz.snd
  have lookup := P.lookup (fun y => (f (r y)).q) (fun y => (f (r y)).clauses)
    (fun y => (f (r y)).row) q hu.snd hq
  have param (i : Pos) : P u (fun y => (f (r y)).lit (q y) i) := by
    cases i
    · exact lookup.fst
    · exact lookup.snd.fst
    · exact lookup.snd.snd
  let literal (i : Pos) := (((param i).fst.tag false).pair (param i).snd).tag false |>.tag true
  let extra (v : Bool) := ((hq.tag true).pair (P.const _ (.bit v))).tag false |>.tag true
  let cornerCode (i : Pos) := ((hq.pair hj).pair (P.const _ (Key.pos i))).tag true |>.tag true
  refine P.boolCases (v := fun y t => endpoint b (f (r y)) (.inr (.inr ((z y).1,t)))) ht ?_
  intro t
  refine P.posCases (fun y p => endpoint b (f (r y)) (.inr (.inr (((z y).1.1,p),t)))) hp ?_
  intro p
  cases t with
  | false =>
    cases b
    · exact cornerCode p
    · exact cornerCode (next p)
  | true =>
    cases b with
    | false => exact cornerCode p
    | true =>
      refine P.boolCases (v := fun y v => endpoint true (f (r y))
        (.inr (.inr (((q y,v),p),true)))) hj ?_
      intro v
      cases v <;> cases p
      · exact literal .left
      · exact literal .mid
      · exact extra false
      · exact extra true
      · exact literal .right
      · exact P.const _ (.pair (.bit false) (Key.pos .mid))

private theorem endpoints (b : Bool) : P.Each (code ∘ f) (fun x => (f x).edgeKey) (fun x => endpoint b (f x)) := by
  refine P.Each.sum _ _ ?_ (P.Each.sum _ _ ?_ (tests f b))
  · apply P.Each.intro
    intro Y r u pos _ hp
    refine P.posCases (fun y p => endpoint b (f (r y)) (.inl p)) hp ?_
    intro p
    cases b
    · exact P.const _ (.pair (.bit false) (Key.pos p))
    · exact P.const _ (.pair (.bit false) (Key.pos (next p)))
  · apply P.Each.intro
    intro Y r u z _ hz
    refine P.posCases (fun y p => endpoint b (f (r y)) (.inr (.inl ((z y).1,p)))) hz.snd ?_
    intro p
    let l (j : Bool) := (hz.fst.pair (P.const _ (.bit j))).tag false |>.tag true
    let t := P.const u (.pair (.bit false) (Key.pos .right))
    cases b <;> cases p
    · exact l false
    · exact l true
    · exact t
    · exact l true
    · exact t
    · exact l false

theorem graph_uniform : P (code ∘ f) (fun x => (f x).graph.code) := by
  refine (edgeList f).pair (P.tab (fun x => (f x).graph.occ) (fun x => (f x).graph.os)
    (fun x i => (f x).graph.vert (vertex (f x).graph.g i)) ?_ ?_)
  · exact P.cross _ _ _ _ (P.cross _ _ _ _ (edgeList f) (P.const _ _)) (P.const _ _)
  · intro Y r u i hu hi
    have d : P u (fun y => D.bit (i y).1.2) := hi.fst.snd
    have s : P u (fun y => D.bit (i y).2) := hi.snd
    refine P.boolCases (v := fun y b => endpoint b (f (r y)) (i y).1.1) (d.bitXor s) ?_
    intro b
    exact (endpoints f b).call r (fun y => (i y).1.1) hu hi.fst.fst

end CNF

theorem graph_time (f : X → CNF) (h : P e (fun x => (f x).code)) :
    ∃ a : X → Graph, P e (fun x => (a x).code) ∧
      ∀ x, GraphSAT.Sat (f x).f ↔ GraphSlots.Colourable (a x).g :=
  ⟨fun x => (f x).graph,(CNF.graph_uniform f).pull id h,
   fun x => GraphSAT.sat_iff_colourable (f x).f⟩

#print axioms graph_time
end TreeTime
