import SiteKey

/-! Generating the H- and J-arrows and the part name of every site.
The last two or three entries for a given port share one lookup of
the corresponding string data. -/
namespace TreeTime
open GraphSlots FourPositions
variable {X : Type} {e : X → D}

theorem P.row {i h j p : X → D} (a : P e i) (b : P e h) (c : P e j) (d : P e p) :
    P e (fun x => D.pair (i x) (.pair (h x) (.pair (j x) (p x)))) :=
  a.pair (b.pair (c.pair d))

namespace Graph

def raw (a : Graph) (w : Wiring a.g) (i : Site w.short) :=
  let k := a.site w.short
  D.pair (k i) (.pair (k (H w.rotation.next w.wire i))
    (.pair (k (J w.rotation.next w.wire i)) (a.partKey (part i))))

variable (a : X → Graph) (w : ∀ x, Wiring (a x).g)

theorem productRow (d : ∀ x, Directed (a x).E) (q i : X → Point)
    (hw : P e (fun x => (a x).wiring (a x).port (w x)))
    (hd : P e (fun x => (a x).directed (d x)))
    (hq : P e (fun x => Key.point (q x))) (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => (a x).raw (w x) (.prod (d x) (q x) (i x))) := by
  let src (t : Point) := ((hd.pair (P.const _ (Key.point t))).pair hi).label 0
  let first (b : Bool) := (((hd.pair (P.const _ (.bit b))).pair hi).label 0).label 5
  have next (b : Bool) := (rot_time a (fun x => (w x).rotation)
    (fun x => (d x,b)) hw.fst (hd.pair (P.const _ (.bit b)))).fst
  let copy (b : Bool) (q : Slot) := ((((next b).pair (P.const _ (.bit false))).pair
    (P.const _ (Key.slot q))).pair hi).label 1
  refine P.pointCases (fun x t => (a x).raw (w x) (.prod (d x) t (i x))) hq ?_
  intro t
  cases t
  · exact (src .A).row (first false) (copy false .c) (hd.label 0)
  · exact (src .B).row (copy false .a) (copy true .c) (hd.label 0)
  · exact (src .C).row (copy true .a) (first true) (hd.label 0)
  · exact (src .D).row (first true) (first false) (hd.label 0)

theorem copyRow (k : ∀ x, Copy (a x).E) (q : X → Slot) (i : X → Point)
    (hk : P e (fun x => (a x).copy (k x)))
    (hq : P e (fun x => Key.slot (q x))) (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => (a x).raw (w x) (.dup (k x) (q x) (i x))) := by
  let src (t : Slot) := ((hk.pair (P.const _ (Key.slot t))).pair hi).label 1
  let first (b : Bool) := (((hk.pair (P.const _ (.bit b))).pair hi).label 1).label 5
  let copy (t : Slot) := (((hk.fst.pair (P.const _ (.bit true))).pair
    (P.const _ (Key.slot t))).pair hi).label 1
  let prod (t : Point) := ((hk.fst.fst.pair (P.const _ (Key.point t))).pair hi).label 0
  have last : P e (fun x => D.bit (k x).2) := hk.snd
  have side : P e (fun x => D.bit (k x).1.2) := hk.fst.snd
  have h : P e (fun x => (a x).site (w x).short (intoH (k x) (i x))) := by
    refine (last.cond (side.cond (prod .B) (prod .D)) (copy .a)).cast ?_
    intro x
    unfold intoH
    split <;> first | rfl | split <;> rfl
  have j : P e (fun x => (a x).site (w x).short (intoJ (k x) (i x))) := by
    refine (last.cond (side.cond (prod .D) (prod .B)) (copy .c)).cast ?_
    intro x
    unfold intoJ
    split <;> first | rfl | split <;> rfl
  refine P.slotCases (fun x t => (a x).raw (w x) (.dup (k x) t (i x))) hq ?_
  intro t
  cases t
  · exact (src .a).row (first false) j (hk.label 1)
  · exact (src .b).row h (first true) (hk.label 1)
  · exact (src .c).row (first true) (first false) (hk.label 1)

theorem edgeRow (d : ∀ x, Directed (a x).E) (i : X → Point)
    (hd : P e (fun x => (a x).directed (d x))) (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => (a x).raw (w x) (.es (d x) (i x))) :=
  ((hd.pair hi).label 2).row
    (((hd.pair (P.const _ (Key.point .A))).pair hi).label 0)
    (((hd.pair (P.const _ (Key.point .C))).pair hi.backPoint).label 0)
    (hd.label 2)

theorem copySrcRow (k : ∀ x, Copy (a x).E) (i : X → Point)
    (hk : P e (fun x => (a x).copy (k x))) (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => (a x).raw (w x) (.cs (k x) (i x))) :=
  ((hk.pair hi).label 3).row
    (((hk.pair (P.const _ (Key.slot .c))).pair hi).label 1)
    (((hk.pair (P.const _ (Key.slot .b))).pair hi).label 1)
    (hk.label 3)

theorem spareRow (b : Bool) : P e (fun x => (a x).raw (w x) (.spare b)) :=
  ((P.const e (.bit b)).label 4).row
    (((P.const e (.bit b)).label 2).label 5)
    (((P.const e (.bit (!b))).label 2).label 5)
    ((P.const e .nil).label 4)

private theorem heads : P.Each e (fun x => (a x).port)
    (fun x p => .pair ((a x).site (w x).short (headH p))
      ((a x).site (w x).short (headJ p))) := by
  apply P.Each.port a
  · apply P.Each.intro
    intro Y g u z _ hz
    let d := hz.fst.fst
    let i := hz.snd
    let prod (t : Point) := ((d.pair (P.const _ (Key.point t))).pair i).label 0
    let src := (d.pair i).label 2
    let p (y : Y) b := Port.prod (z y).1.1 b (z y).2
    refine P.boolCases (v := fun y b => .pair ((a (g y)).site (w (g y)).short (headH (p y b)))
      ((a (g y)).site (w (g y)).short (headJ (p y b)))) hz.fst.snd ?_
    intro b
    cases b
    · exact (prod .C).pair (prod .A)
    · exact src.pair src
  · apply P.Each.intro
    intro Y g u z _ hz
    let k := hz.fst.fst
    let i := hz.snd
    let dup (t : Slot) := ((k.pair (P.const _ (Key.slot t))).pair i).label 1
    let src := (k.pair i).label 3
    let p (y : Y) b := Port.dup (z y).1.1 b (z y).2
    refine P.boolCases (v := fun y b => .pair ((a (g y)).site (w (g y)).short (headH (p y b)))
      ((a (g y)).site (w (g y)).short (headJ (p y b)))) hz.fst.snd ?_
    intro b
    cases b
    · exact (dup .b).pair (dup .a)
    · exact src.pair src
  · apply P.Each.intro
    intro Y g u z _ hz
    exact (hz.label 4).pair (hz.label 4)

theorem stringRows (p : ∀ x, Port (a x).E)
    (hw : P e (fun x => (a x).wiring (a x).port (w x)))
    (hp : P e (fun x => (a x).port (p x))) :
    P e (fun x => D.list ((segment (w x).short (p x)).map ((a x).raw (w x)))) := by
  have data := P.lookup (fun x => (a x).port) (fun x => (a x).ps)
    (fun x i => .pair ((a x).port ((w x).wire i)) (.bit ((w x).short i))) p hw.snd hp
  have short : P e (fun x => D.bit ((w x).short (p x))) := data.snd
  have t := (heads (e := e) a w).call id (fun x => (w x).wire (p x)) (P.arg e) data.fst
  let start := hp.label 5
  let mid := hp.label 6
  let last := hp.label 7
  let tail := (last.row t.fst t.snd last).pair (P.const _ .nil)
  let small := (start.row last last start).pair tail
  let large := (start.row mid mid start).pair ((mid.row last last mid).pair tail)
  refine (short.cond small large).cast ?_
  intro x
  cases h : (w x).short (p x) <;>
    simp only [segment,List.map_cons,List.map_nil,raw,H,J,second,h,
      Bool.true_eq_false,↓reduceDIte] <;> rfl

end Graph
end TreeTime
