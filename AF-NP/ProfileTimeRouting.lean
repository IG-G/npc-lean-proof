import ProfileTimeRoutingChart
import ProfileTimeArithmetic
import ProfileTimeCycles

/-! Public cost computation. The construction uses three permutation
cycle counts, the two cover lengths, and the length of the printed
table. All numerical arguments and costs in this module are unary. -/
namespace Count.Profile.Routing
open TreeTime

variable {X : Type} {e : X → TreeTime.D}

namespace Runtime

private theorem size_time (s : X → Space) (h : P e (fun x => (s x).code)) :
    P e (fun x => TreeTime.D.num (s x).l.xs.length) :=
  (P.length (xs := fun x => (s x).l.xs.map (s x).k.code) h).cast
    (fun _ => by rw [List.length_map])

private theorem cube_time (s : X → Space) (p : ∀ x, Lift.Perm (s x).A)
    (h : P e (fun x => (s x).code)) (hp : P e (fun x => (s x).fn (p x).f)) :
    P e (fun x => TreeTime.D.num (Completion.cycles (cube (p x).f) (s x).l.xs)) := by
  let f (x : X) := (p x).f
  have sq := P.compose s f f h hp hp
  exact P.cycles s (fun x => cube (f x))
    (fun x => (p x).inj.comp ((p x).inj.comp (p x).inj)) h
    (P.compose s f (fun x => f x ∘ f x) h hp sq)

end Runtime

namespace Input
variable (a : Input) {n : Nat} (w : a.Closed n)

noncomputable def outputCode : TreeTime.D :=
  let z := a.partition w
  .pair (.table (Reduction.tableEntries (a.target w)))
    (.pair (.num z.n) (.pair (.num z.l.xs.length)
      (.pair (.num (Completion.cycles z.J.f z.l.xs)) (.num (w.K a.ports.l)))))

end Input

variable (a : X → Input) {n : Nat} (w : ∀ x, (a x).Closed n)

theorem output_time (h : P e (fun x => (a x).code))
    (hw : P e (fun x => (a x).wireCode (w x))) :
    P e (fun x => (a x).outputCode (w x)) := by
  let b (x) := (a x).extended (w x).plan
  let l (x) := (w x).len
  have hb := Input.extended_time a (fun x => (w x).plan) h hw.fst
  have ht := Input.table_time a w h hw
  have hn := P.length (xs := fun x =>
    (Reduction.tableEntries ((a x).target (w x))).map Key.nats.code) ht
  have hd := Runtime.System.dom_time b l hb hw.snd
  let s (x) := (b x).dom (l x)
  have hm := Runtime.size_time s hd
  have hj := P.cycles s (fun x => ((a x).partition (w x)).J.f)
    (fun x => ((a x).partition (w x)).J.inj) hd (Runtime.System.j_time b l hb hw.snd)
  have hs := Runtime.size_time (fun x => (b x).strings (l x))
    (Runtime.System.strings_time b l hb hw.snd)
  have hp := Input.ports_time a h
  have hσ := Runtime.cube_time (fun x => (a x).ports) (fun x => (w x).plan.σ) hp hw.fst.fst
  have hτ := Runtime.cube_time (fun x => (a x).ports) (fun x => (w x).plan.τ) hp hw.fst.snd.fst
  simp only [List.length_map,Reduction.tableEntries,List.length_ofFn] at hn
  exact ht.pair (hn.pair (hm.pair (hj.pair (Count.plus (Count.plus hs hσ) hτ))))

theorem print_shift_time (h : P e (fun x => (a x).code))
    (hw : P e (fun x => (a x).wireCode (w x))) {T k : X → Nat}
    (hT : P e (fun x => TreeTime.D.num (T x))) (hk : P e (fun x => TreeTime.D.num (k x))) :
    P e (fun x => TreeTime.D.pair (.table (Reduction.tableEntries ((a x).target (w x))))
      (.num ((a x).B (w x) (T x) (k x)))) := by
  let z (x) := (a x).partition (w x)
  have u := output_time a w h hw
  have hn : P e (fun x => TreeTime.D.num (z x).n) := u.snd.fst
  have hm : P e (fun x => TreeTime.D.num (z x).l.xs.length) := u.snd.snd.fst
  have hj : P e (fun x => TreeTime.D.num (Completion.cycles (z x).J.f (z x).l.xs)) :=
    u.snd.snd.snd.fst
  have hK : P e (fun x => TreeTime.D.num ((w x).K (a x).ports.l)) := u.snd.snd.snd.snd
  have c (r : Nat) := P.const e (TreeTime.D.num r)
  have hL := Count.times (c 100) hm
  have base := Count.plus hn.succ (Count.times (c 12) hk)
  have cost := Count.plus (Count.plus (Count.plus (Count.times (Count.times (c 3) hm) hL)
    hj) hK) (Count.times (c 468) hT)
  exact u.fst.pair (Count.half (Count.minus base cost))

#print axioms output_time
#print axioms print_shift_time
end Count.Profile.Routing
