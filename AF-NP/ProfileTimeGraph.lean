import ProfileTimeGraphMarks

/-! Generating the triangle graph and its vertex table, including the
extra edge entries selected by the marked input list. -/
namespace Count.Profile.Emit.Data
open TreeTime GraphSAT
open GraphSlots (Occ vertex)

noncomputable section

def gr (d : Data) : Graph :=
  ⟨Schedule.Ed d.T,Vertex d.f.V d.f.Q ⊕ Fin d.T,(Key.fin _).prod Key.pos,
    d.f.vertexKey.sum (Key.fin _),Schedule.listed d.T,Schedule.netGraph d.M⟩

variable {X : Type} {e : X → TreeTime.D} (d : X → Data) (hd : P e (fun x => (d x).code))
include hd

private theorem edge_time : P.Each e (fun x => (d x).entryKey)
    (fun x v => (d x).f.edgeKey (Sum.elim id (markEdge (d x).a (d x).L) v)) := by
  refine P.Each.sum _ _ ?_ ?_
  · apply P.Each.intro
    intro Y s u i _ hi
    exact hi
  · apply P.Each.intro
    intro Y s u i hs hi
    have wire := get_time (fun y => (d (s y)).a.wkey) (fun y => (d (s y)).L)
      (fun y => (i y).1) (hd.pull s hs).snd hi.fst
    refine P.boolCases (v := fun y b => (d (s y)).f.edgeKey
      (markEdge (d (s y)).a (d (s y)).L ((i y).1,b))) hi.snd ?_
    intro b
    cases b
    · exact (((wire.tag false).pair (P.const _ (Key.pos .left))).tag false).tag true
    · exact P.const _ (.pair (.bit false) (Key.pos .mid))

private theorem original_vertex (i : ∀ x, Fin (d x).T)
    (hi : P e (fun x => Key.fin _ (i x))) (b : Bool) :
    P e (fun x => (d x).f.vertexKey (graph (d x).f.f ((d x).r (i x)) b)) := by
  have hr := (edge_time d hd).call id (fun x => (d x).idx.toFun (i x)) (P.arg e)
    (entry_time d hd i hi)
  have lookup := P.lookup (fun x => (d x).f.graph.occ) (fun x => (d x).f.graph.os)
    (fun x j => (d x).f.graph.vert (vertex (d x).f.graph.g j))
    (fun x => (((d x).r (i x),b),false)) (original_time d hd).snd
    ((hr.pair (P.const _ (.bit b))).pair (P.const _ (.bit false)))
  cases b <;> exact lookup

theorem graph_time : P e (fun x => (d x).gr.code) := by
  have edges : P e (fun x => (d x).gr.edge.pack (d x).gr.l.xs) :=
    P.cross _ _ _ _ (T_time d hd).range (P.const _ _)
  refine edges.pair (P.tab (fun x => (d x).gr.occ) (fun x => (d x).gr.os)
    (fun x i => (d x).gr.vert (vertex (d x).gr.g i)) ?_ ?_)
  · exact P.cross _ _ _ _ (P.cross _ _ _ _ edges (P.const _ _)) (P.const _ _)
  · intro Y s u j hs hj
    let i (y : Y) := (j y).1.1.1
    have hi : P u (fun y => Key.fin _ (i y)) := hj.fst.fst.fst
    have old (b : Bool) := (original_vertex (d ∘ s) (hd.pull s hs) i hi b).tag false
    have side : P u (fun y => TreeTime.D.bit ((j y).1.2 ^^ (j y).2)) :=
      P.bitXor hj.fst.snd hj.snd
    refine P.boolCases (v := fun y b => (d (s y)).gr.vert ((d (s y)).gr.g ((j y).1.1) b))
      side ?_
    intro b
    refine P.posCases (fun y p => (d (s y)).gr.vert ((d (s y)).gr.g (i y,p) b))
      hj.fst.fst.snd ?_
    intro p
    cases p <;> cases b
    · exact old false
    · exact old true
    · exact old true
    · exact hi.tag true
    · exact hi.tag true
    · exact old false

end
#print axioms graph_time
end Count.Profile.Emit.Data
