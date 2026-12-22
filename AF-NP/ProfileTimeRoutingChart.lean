import ProfileTimeRoutingThreads

/-! Number a part by the index of its first appearance in the domain
cover. This gives exactly the chart used by the partition bijection. -/
namespace Count.Profile.Routing
open TreeTime

namespace Runtime.System
variable (s : System) (len : s.ports.A → Nat)

noncomputable def numbered (i : Domain s.sites.A len) : TreeTime.D :=
  .pair ((s.dom len).k (s.c.thH len i)) (.pair ((s.dom len).k (s.c.thJ len i))
    (.num (GraphSlots.number (s.dom len).l (s.c.label len) i)))

private theorem key_number {I B : Type} (l : Lift.Cover I) (part : I → B) (k : Key B) (i : I) :
    (l.xs.map (fun j => k (part j))).idxOf (k (part i)) = GraphSlots.number l part i := by
  classical
  have eq := k.idxOf_map (l.xs.map part) (part i)
  rw [List.map_map] at eq
  exact eq

variable {X : Type} {e : X → TreeTime.D} (b : X → System) (l : ∀ x, (b x).ports.A → Nat)

theorem numbered_time (h : P e (fun x => (b x).code))
    (hl : P e (fun x => (b x).ports.tab fun p => .num (l x p))) :
    P e (fun x => ((b x).dom (l x)).tab ((b x).numbered (l x))) := by
  let s (x : X) := (b x).dom (l x)
  let part (x : X) (i : (s x).A) := (b x).labelKey (l x) ((b x).c.label (l x) i)
  have rows := row_time b l h hl
  have hd := dom_time b l h hl
  have names := P.map (fun x => (s x).l.xs) (fun x => (s x).k.code) part hd
    (fun r _ i hr hi => (rows.call r i hr hi).snd.snd)
  apply P.build s _ hd
  intro Y r d i hr hi
  have v := rows.call r i hr hi
  refine v.fst.pair (v.snd.fst.pair (((names.pull r hr).idxOf v.snd.snd).cast ?_))
  intro y
  exact congrArg TreeTime.D.num (key_number (s (r y)).l ((b (r y)).c.label (l (r y)))
    ((b (r y)).labelKey (l (r y))) (i y))

theorem j_time (h : P e (fun x => (b x).code))
    (hl : P e (fun x => (b x).ports.tab fun p => .num (l x p))) :
    P e (fun x => ((b x).dom (l x)).fn ((b x).c.thJ (l x))) :=
  P.buildFn (fun x => (b x).dom (l x)) _ (dom_time b l h hl)
    (fun r _ i hr hi => ((row_time b l h hl).call r i hr hi).snd.fst)

end Runtime.System

namespace Input
variable (a : Input) {n : Nat} (w : a.Closed n)

noncomputable def partition := w.partition a.sites.l a.ports.l a.anchor

noncomputable def target : Reduction.Target :=
  ⟨(a.partition w).n,(a.partition w).pos,(a.partition w).C⟩

noncomputable def B (T k : Nat) := (a.partition w).B (w.K a.ports.l) T k

noncomputable def chart : ChartInput :=
  let z := a.partition w
  ⟨_,((a.extended w.plan).dom w.len).k,z.l,z.H,z.J,z.part,z.a,z.positive,z.fullHJ⟩

variable {X : Type} {e : X → TreeTime.D} (b : X → Input) (v : ∀ x, (b x).Closed n)

theorem chart_time (h : P e (fun x => (b x).code))
    (hv : P e (fun x => (b x).wireCode (v x))) :
    P e (fun x => ((b x).chart (v x)).code) := by
  have he := extended_time b (fun x => (v x).plan) h hv.fst
  exact ((h.fst.fst.tag false).tag false).pair
    (Runtime.System.numbered_time (fun x => (b x).extended (v x).plan) (fun x => (v x).len)
      he hv.snd)

theorem table_time (h : P e (fun x => (b x).code))
    (hv : P e (fun x => (b x).wireCode (v x))) :
    P e (fun x => TreeTime.D.table (Reduction.tableEntries ((b x).target (v x)))) :=
  TreeTime.print_time (fun x => (b x).chart (v x)) (chart_time b v h hv)

#print axioms chart_time
#print axioms table_time
end Input
end Count.Profile.Routing
