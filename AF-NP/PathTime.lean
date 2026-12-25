import PortTime

/-! Generating the phased path permutation by table lookups.
The two choices of phase use the same directed occurrence order. -/
namespace TreeTime
open GraphSlots
variable {X : Type} {e : X → D} (a : X → Graph) (r : ∀ x, Rotation (a x).g)

theorem rot_time (o : ∀ x, Occ (a x).E)
    (hr : P e (fun x => (a x).rot (r x)))
    (ho : P e (fun x => (a x).occ (o x))) :
    P e (fun x => D.pair ((a x).occ ((r x).next (o x))) ((a x).occ ((r x).prev (o x)))) :=
  P.lookup (fun x => (a x).occ) (fun x => (a x).os)
    (fun x i => .pair ((a x).occ ((r x).next i)) ((a x).occ ((r x).prev i))) o hr ho

private theorem startEach (hr : P e (fun x => (a x).rot (r x))) :
    P.Each e (fun x => (a x).port) (fun x i => (a x).port (startH (r x).prev i)) := by
  apply P.Each.port a
  · apply P.Each.intro
    intro Y g u z _ hz
    let d := hz.fst.fst
    let point := hz.snd
    let t := P.const u (.bit true)
    let f := P.const u (.bit false)
    refine P.boolCases (v := fun y j => (a (g y)).port (startH (r (g y)).prev
      (.prod (z y).1.1 j (z y).2))) hz.fst.snd ?_
    intro j
    cases j
    · exact ((d.pair t).pair point).label 0
    · exact ((((d.pair f).pair t).pair f).pair point).label 1
  · apply P.Each.intro
    intro Y g u z hu hz
    let oc := hz.fst.fst.fst
    let point := hz.snd
    let t := P.const u (.bit true)
    let f := P.const u (.bit false)
    refine P.boolCases (v := fun y j => (a (g y)).port (startH (r (g y)).prev
      (.dup (z y).1.1 j (z y).2))) hz.fst.snd ?_
    intro j
    cases j with
    | true =>
      refine (((hz.fst.fst.pair t).pair point).label 1).cast ?_
      intro y
      simp only [startH]
      rfl
    | false =>
      refine P.boolCases (v := fun y b => (a (g y)).port (startH (r (g y)).prev
        (.dup ((z y).1.1.1,b) false (z y).2))) hz.fst.fst.snd ?_
      intro b
      cases b with
      | true => exact (((oc.pair f).pair f).pair point).label 1
      | false =>
        have prev := (rot_time (a ∘ g) (fun y => r (g y)) (fun y => (z y).1.1.1)
          (hr.pull g hu) oc).snd
        have bit : P u (fun y => D.bit ((r (g y)).prev (z y).1.1.1).2) := prev.snd
        refine (bit.cond (((prev.fst.pair f).pair point).label 0)
          (((((prev.fst.pair t).pair t).pair f).pair point).label 1)).cast ?_
        intro y
        rw [startH]
        split <;> rfl
  · apply P.Each.intro
    intro Y g u b _ hb
    exact hb.label 2

theorem start_time (i : ∀ x, Port (a x).E) (_h : P e (fun x => (a x).code))
    (hr : P e (fun x => (a x).rot (r x))) (hi : P e (fun x => (a x).port (i x))) :
    P e (fun x => (a x).port (startH (r x).prev (i x))) :=
  (startEach a r hr).call id i (P.arg e) hi

private def altKey (x : X) (p : Port (a x).E) (b : Bool) :=
  ((a x).port.prod Key.bits) (pathAlt (r x).next (p,b))

private theorem altEach (hr : P e (fun x => (a x).rot (r x))) (b : Bool) :
    P.Each e (fun x => (a x).port) (fun x i => altKey a r x i b) := by
  apply P.Each.port a
  · apply P.Each.intro
    intro Y g u z hu hz
    let d := hz.fst.fst
    let point := hz.snd
    let t := P.const u (.bit true)
    let f := P.const u (.bit false)
    have next (j : Bool) := (rot_time (a ∘ g) (fun y => r (g y))
      (fun y => ((z y).1.1,j)) (hr.pull g hu) (d.pair (P.const u (.bit j)))).fst
    refine P.boolCases (v := fun y j => altKey a r (g y) (.prod (z y).1.1 j (z y).2) b)
      hz.fst.snd ?_
    intro j
    cases j <;> cases b
    · exact (((d.pair t).pair point).label 0).pair f
    · exact (((d.pair f).pair point).label 0).pair t
    · have hp : P u (fun y => Key.point (z y).2) := point
      exact (((((next true).pair t).pair t).pair hp.backPoint).label 1).pair t
    · exact (((((next false).pair f).pair t).pair point).label 1).pair t
  · apply P.Each.intro
    intro Y g u z hu hz
    let k := hz.fst.fst
    let d := k.fst.fst
    let point := hz.snd
    let t := P.const u (.bit true)
    let f := P.const u (.bit false)
    have next (j : Bool) := (rot_time (a ∘ g) (fun y => r (g y))
      (fun y => ((z y).1.1.1.1,j)) (hr.pull g hu) (d.pair (P.const u (.bit j)))).fst
    refine P.boolCases (v := fun y j => altKey a r (g y) (.dup (z y).1.1 j (z y).2) b)
      hz.fst.snd ?_
    intro j
    cases j <;> cases b
    · exact (((k.pair t).pair point).label 1).pair f
    · exact (((k.pair f).pair point).label 1).pair t
    · refine P.boolCases (v := fun y u => altKey a r (g y)
        (.dup ((z y).1.1.1,u) true (z y).2) false) hz.fst.fst.snd ?_
      intro m
      refine P.boolCases (v := fun y j => altKey a r (g y)
        (.dup (((z y).1.1.1.1,j),m) true (z y).2) false) hz.fst.fst.fst.snd ?_
      intro l
      cases m <;> cases l
      · exact (((((next false).pair t).pair t).pair point).label 1).pair t
      · exact (((d.pair t).pair point).label 0).pair t
      · exact (((d.pair f).pair point).label 0).pair f
      · exact (((((next true).pair f).pair t).pair point).label 1).pair t
    · refine ((((k.pair f).pair point).label 1).pair f).cast ?_
      intro y
      simp only [altKey,pathAlt]
      rfl
  · apply P.Each.intro
    intro Y g u j _ hj
    have m : P u (fun y => D.bit (j y)) := hj
    cases b
    · exact (m.bitNot.label 2).pair (P.const u (.bit false))
    · exact (m.label 2).pair (P.const u (.bit true))

theorem paths_time (h : P e (fun x => (a x).code))
    (hr : P e (fun x => (a x).rot (r x))) :
    P e (fun x => (a x).paths (a x).port (r x)) := by
  let k (x) := (a x).port.prod Key.bits
  refine P.tab k (fun x => cross (a x).ps bits)
    (fun x i => k x (routes (r x) i)) (P.cross _ _ _ _ (port_time a h) (P.const _ _)) ?_
  intro Y g u i hu hi
  refine P.boolCases (v := fun y b => altKey a r (g y)
    (startH (r (g y)).prev (i y).1) b) hi.snd ?_
  intro b
  exact (altEach a r hr b).call g (fun y => startH (r (g y)).prev (i y).1) hu
    ((startEach a r hr).call g (fun y => (i y).1) hu hi.fst)

#print axioms start_time
#print axioms paths_time
end TreeTime
