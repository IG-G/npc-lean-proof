import ProfileTimeGraphRotation
import SiteRows

/-! The four site families for the open profile core. An outgoing arc
has one additional tag distinguishing an internal site from a port. -/
namespace Count.Profile.Emit
open TreeTime FourPositions Core
open GraphSlots (Directed Occ Copy Rotation Slot points slots)

def port (a : Graph) : Key (Port a.E) where
  code
    | .prod d j i => .pair (.num 0) (.pair (.pair (a.directed d) (.bit j)) (Key.point i))
    | .dup k j i => .pair (.num 1) (.pair (.pair (a.copy k) (.bit j)) (Key.point i))
  inj := by
    intro i j h
    cases i <;> cases j <;> simp at h
    · rw [a.directed.inj h.1.1, Key.bits.inj h.1.2, Key.point.inj h.2]
    · rw [a.copy.inj h.1.1, Key.bits.inj h.1.2, Key.point.inj h.2]

def partKey (a : Graph) : Key (Part a.E) where
  code
    | .prod d => .pair (.num 0) (a.directed d)
    | .dup k => .pair (.num 1) (a.copy k)
    | .es d => .pair (.num 2) (a.directed d)
    | .cs k => .pair (.num 3) (a.copy k)
  inj := by
    intro i j h
    cases i <;> cases j <;> simp only [D.pair.injEq, D.num_inj.eq_iff] at h
    all_goals first | rfl | (exact absurd h.1 (by decide)) |
      (rw [a.directed.inj h.2]) | (rw [a.copy.inj h.2])

def site (a : Graph) : Key (Site a.E) where
  code
    | .prod d q i => .pair (.num 0) (.pair (.pair (a.directed d) (Key.point q)) (Key.point i))
    | .dup k q i => .pair (.num 1) (.pair (.pair (a.copy k) (Key.slot q)) (Key.point i))
    | .es d i => .pair (.num 2) (.pair (a.directed d) (Key.point i))
    | .cs k i => .pair (.num 3) (.pair (a.copy k) (Key.point i))
  inj := by
    intro i j h
    cases i <;> cases j <;> simp only [D.pair.injEq, D.num_inj.eq_iff] at h
    all_goals try exact absurd h.1 (by decide)
    · rw [a.directed.inj h.2.1.1, Key.point.inj h.2.1.2, Key.point.inj h.2.2]
    · rw [a.copy.inj h.2.1.1, Key.slot.inj h.2.1.2, Key.point.inj h.2.2]
    · rw [a.directed.inj h.2.1, Key.point.inj h.2.2]
    · rw [a.copy.inj h.2.1, Key.point.inj h.2.2]

variable {X : Type} {e : X → TreeTime.D}

theorem halfTime {i : X → Point} (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => Key.point (Profile.D (i x))) :=
  P.pointCases (fun _ j => Key.point (Profile.D j)) hi (fun _ => P.const _ _)

def raw (a : Graph) (w : Rotation a.g) (i : Site a.E) :=
  let k := (site a).sum (port a)
  TreeTime.D.pair (site a i) (.pair (k (H w.next i)) (.pair (k (J w.next i)) (partKey a (part i))))

variable (a : X → Graph) (w : ∀ x, Rotation (a x).g)

theorem productRow (d : ∀ x, Directed (a x).E) (q i : X → Point)
    (hw : P e (fun x => (a x).rot (w x)))
    (hd : P e (fun x => (a x).directed (d x)))
    (hq : P e (fun x => Key.point (q x))) (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => raw (a x) (w x) (.prod (d x) (q x) (i x))) := by
  let src (t : Point) := ((hd.pair (P.const _ (Key.point t))).pair hi).label 0
  let first (b : Bool) := (((hd.pair (P.const _ (.bit b))).pair hi).label 0).tag true
  have next (b : Bool) := (rot_time a w
    (fun x => (d x,b)) hw (hd.pair (P.const _ (.bit b)))).fst
  let copy (b : Bool) (q : Slot) {j : X → Point} (hj : P e (fun x => Key.point (j x))) := ((((next b).pair (P.const _ (.bit false))).pair
    (P.const _ (Key.slot q))).pair hj).label 1 |>.tag false
  refine P.pointCases (fun x t => raw (a x) (w x) (.prod (d x) t (i x))) hq ?_
  intro t
  cases t
  · exact (src .A).row (first false) (copy false .c (halfTime hi)) (hd.label 0)
  · exact (src .B).row (copy false .a hi) (copy true .c (halfTime hi)) (hd.label 0)
  · exact (src .C).row (copy true .a hi) (first true) (hd.label 0)
  · exact (src .D).row (first true) (first false) (hd.label 0)

theorem copyRow (k : ∀ x, Copy (a x).E) (q : X → Slot) (i : X → Point)
    (hk : P e (fun x => (a x).copy (k x)))
    (hq : P e (fun x => Key.slot (q x))) (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => raw (a x) (w x) (.dup (k x) (q x) (i x))) := by
  let src (t : Slot) := ((hk.pair (P.const _ (Key.slot t))).pair hi).label 1
  let first (b : Bool) := (((hk.pair (P.const _ (.bit b))).pair hi).label 1).tag true
  let copy (t : Slot) {j : X → Point} (hj : P e (fun x => Key.point (j x))) := (((hk.fst.pair (P.const _ (.bit true))).pair
    (P.const _ (Key.slot t))).pair hj).label 1
  let prod (t : Point) := ((hk.fst.fst.pair (P.const _ (Key.point t))).pair hi).label 0
  have last : P e (fun x => D.bit (k x).2) := hk.snd
  have side : P e (fun x => D.bit (k x).1.2) := hk.fst.snd
  have h : P e (fun x => site (a x) (intoH (k x) (i x))) := by
    refine (last.cond (side.cond (prod .B) (prod .D)) (copy .a hi)).cast ?_
    intro x
    unfold intoH
    split <;> first | rfl | split <;> rfl
  have j : P e (fun x => site (a x) (intoJ (k x) (i x))) := by
    refine (last.cond (side.cond (prod .D) (prod .B)) (copy .c (halfTime hi))).cast ?_
    intro x
    unfold intoJ
    split <;> first | rfl | split <;> rfl
  refine P.slotCases (fun x t => raw (a x) (w x) (.dup (k x) t (i x))) hq ?_
  intro t
  cases t
  · exact (src .a).row (first false) (j.tag false) (hk.label 1)
  · exact (src .b).row (h.tag false) (first true) (hk.label 1)
  · exact (src .c).row (first true) (first false) (hk.label 1)

theorem edgeRow (d : ∀ x, Directed (a x).E) (i : X → Point)
    (hd : P e (fun x => (a x).directed (d x))) (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => raw (a x) (w x) (.es (d x) (i x))) :=
  ((hd.pair hi).label 2).row
    ((((hd.pair (P.const _ (Key.point .A))).pair hi).label 0).tag false)
    ((((hd.pair (P.const _ (Key.point .C))).pair hi.backPoint).label 0).tag false)
    (hd.label 2)

theorem copySrcRow (k : ∀ x, Copy (a x).E) (i : X → Point)
    (hk : P e (fun x => (a x).copy (k x))) (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => raw (a x) (w x) (.cs (k x) (i x))) :=
  ((hk.pair hi).label 3).row
    ((((hk.pair (P.const _ (Key.slot .c))).pair hi).label 1).tag false)
    ((((hk.pair (P.const _ (Key.slot .b))).pair hi).label 1).tag false)
    (hk.label 3)

theorem rawSites (h : P e (fun x => (a x).code))
    (hw : P e (fun x => (a x).rot (w x))) :
    P e (fun x => D.list ((siteCover (a x).l).xs.map (raw (a x) (w x)))) := by
  have directed := P.cross (fun x => (a x).edge) (fun _ => Key.bits)
    (fun x => (a x).l) (fun _ => GraphSlots.bits) h.fst (P.const e _)
  have copies := copy_time a h
  have pt := P.const e (Key.point.pack points.xs)
  have sl := P.const e (Key.slot.pack slots.xs)
  have es := P.cross _ (fun _ => Key.point) _ (fun _ => points) directed pt
  have cs := P.cross _ (fun _ => Key.point) _ (fun _ => points) copies pt
  have product := P.cross _ (fun _ => Key.point) _ (fun _ => points) es pt
  have copy := P.cross _ (fun _ => Key.point) _ (fun _ => points)
    (P.cross _ (fun _ => Key.slot) _ (fun _ => slots) copies sl) pt
  simp only [siteCover,List.map_append,List.map_map,List.append_nil,
    Function.comp_def]
  apply P.append
  · apply P.map _ _ _ product
    intro Y g u z hu hz
    exact productRow (a ∘ g) (fun y => w (g y)) (fun y => (z y).1.1)
      (fun y => (z y).1.2) (fun y => (z y).2) (hw.pull g hu) hz.fst.fst hz.fst.snd hz.snd
  apply P.append
  · apply P.map _ _ _ copy
    intro Y g u z _ hz
    exact copyRow (a ∘ g) (fun y => w (g y)) (fun y => (z y).1.1)
      (fun y => (z y).1.2) (fun y => (z y).2) hz.fst.fst hz.fst.snd hz.snd
  apply P.append
  · apply P.map _ _ _ es
    intro Y g u z _ hz
    exact edgeRow (a ∘ g) (fun y => w (g y)) (fun y => (z y).1)
      (fun y => (z y).2) hz.fst hz.snd
  apply P.map _ _ _ cs
  intro Y g u z _ hz
  exact copySrcRow (a ∘ g) (fun y => w (g y)) (fun y => (z y).1)
      (fun y => (z y).2) hz.fst hz.snd

#print axioms rawSites
end Count.Profile.Emit
