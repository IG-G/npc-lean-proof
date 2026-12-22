import ProfileTimeCoreSchedule

/-! Generating the port table. The default closure invokes the inverse
rotation twice on a product exit. On a copy exit we use the marked
schedule after applying the half turn where required. -/
namespace Count.Profile.Emit.Data
open TreeTime Core FourPositions
open GraphSlots (Directed Occ Copy Rotation points)
open Schedule (Ed)

noncomputable section

def row (d : Data) (ρ : Rotation d.gr.g) (ha : Alternates ρ.next)
    (p : Port (Ed d.T)) : TreeTime.D :=
  .pair (port d.gr p) (.pair (site d.gr (headH p))
    (.pair (site d.gr (headJ p)) (d.target ((normalize ρ ha).f p))))

variable {X : Type} {e : X → TreeTime.D} (d : X → Data)
  (ρ : ∀ x, Rotation (d x).gr.g) (ha : ∀ x, Alternates (ρ x).next)

private theorem prod_row (z : ∀ x, Directed (Ed (d x).T)) (b : X → Bool) (i : X → Point)
    (hr : P e (fun x => (d x).gr.rot (ρ x)))
    (hz : P e (fun x => (d x).gr.directed (z x)))
    (hb : P e (fun x => D.bit (b x))) (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => (d x).row (ρ x) (ha x) (.prod (z x) (b x) (i x))) := by
  let src (t : Bool) := ((hz.pair (P.const _ (.bit t))).pair hi).label 0
  let prod (t : Point) := ((hz.pair (P.const _ (Key.point t))).pair hi).label 0
  let edge := (hz.pair hi).label 2
  have one := (rot_time (fun x => (d x).gr) ρ (fun x => (z x,false)) hr
    (hz.pair (P.const _ (.bit false)))).snd.fst
  have two := (rot_time (fun x => (d x).gr) ρ
    (fun x => (((ρ x).prev (z x,false)).1,true)) hr
    (one.pair (P.const _ (.bit true)))).snd.fst
  let dest := ((two.pair (P.const _ (.bit true))).pair hi).label 0
  refine P.boolCases (v := fun x t => (d x).row (ρ x) (ha x) (.prod (z x) t (i x))) hb ?_
  intro t
  cases t
  · exact (src false).row (prod .C) (prod .A) (dest.pair (P.const _ (.num (((1 : Fin 3) - Fin.ofNat 3 8).val))))
  · exact (src true).row edge edge ((src false).pair (P.const _ (.num (((1 : Fin 3) - Fin.ofNat 3 1).val))))

private theorem dup_row (z : ∀ x, Copy (Ed (d x).T)) (b : X → Bool) (i : X → Point)
    (hd : P e (fun x => (d x).code)) (hz : P e (fun x => (d x).gr.copy (z x)))
    (hb : P e (fun x => D.bit (b x))) (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => (d x).row (ρ x) (ha x) (.dup (z x) (b x) (i x))) := by
  let src (t : Bool) := ((hz.pair (P.const _ (.bit t))).pair hi).label 1
  let dup (t : GraphSlots.Slot) := ((hz.pair (P.const _ (Key.slot t))).pair hi).label 1
  let copy := (hz.pair hi).label 3
  have adj : P e (fun x => Key.point (adjust (z x) (i x))) := by
    refine (P.cond (t := fun x => (z x).2) hz.snd hi (halfTime hi)).cast ?_
    intro x
    unfold adjust
    split <;> rfl
  have dest := source_time d hd (fun x => (z x).1) (fun x => (z x).2)
    (fun x => adjust (z x) (i x)) hz.fst hz.snd adj
  refine P.boolCases (v := fun x t => (d x).row (ρ x) (ha x) (.dup (z x) t (i x))) hb ?_
  intro t
  cases t
  · exact (src false).row (dup .b) (dup .a) dest
  · exact (src true).row copy copy ((src false).pair (P.const _ (.num (((1 : Fin 3) - Fin.ofNat 3 1).val))))

private theorem map_ports (a : X → Graph) (h : P e (fun x => (a x).code))
    (f : ∀ x, Port (a x).E → TreeTime.D)
    (product : P.Each e (fun x => (a x).occ.prod Key.point)
      (fun x z => f x (.prod z.1.1 z.1.2 z.2)))
    (copies : P.Each e (fun x => ((a x).copy.prod Key.bits).prod Key.point)
      (fun x z => f x (.dup z.1.1 z.1.2 z.2))) :
    P e (fun x => D.list ((portCover (a x).l).xs.map (f x))) := by
  have pt := P.const e (Key.point.pack points.xs)
  have both := P.const e (Key.bits.pack GraphSlots.bits.xs)
  have prod := P.cross _ (fun _ => Key.point) _ (fun _ => points) (occ_time a h) pt
  have side := P.cross _ (fun _ => Key.bits) _ (fun _ => GraphSlots.bits) (copy_time a h) both
  have dup := P.cross _ (fun _ => Key.point) _ (fun _ => points) side pt
  simp only [portCover,List.map_append,List.map_map,List.append_nil,Function.comp_def]
  apply P.append
  · exact P.map _ _ _ prod (fun g _ z hu hz => product.call g z hu hz)
  · exact P.map _ _ _ dup (fun g _ z hu hz => copies.call g z hu hz)

theorem ports_time (hd : P e (fun x => (d x).code))
    (hr : P e (fun x => (d x).gr.rot (ρ x))) :
    P e (fun x => D.list ((portCover (d x).gr.l).xs.map ((d x).row (ρ x) (ha x)))) := by
  refine map_ports (fun x => (d x).gr) (graph_time d hd)
    (fun x => (d x).row (ρ x) (ha x)) ?_ ?_
  · apply P.Each.intro
    intro Y g u z hu hz
    exact prod_row (d ∘ g) (fun y => ρ (g y)) (fun y => ha (g y)) (fun y => (z y).1.1)
      (fun y => (z y).1.2) (fun y => (z y).2) (hr.pull g hu) hz.fst.fst hz.fst.snd hz.snd
  · apply P.Each.intro
    intro Y g u z hu hz
    exact dup_row (d ∘ g) (fun y => ρ (g y)) (fun y => ha (g y)) (fun y => (z y).1.1)
      (fun y => (z y).1.2) (fun y => (z y).2) (hd.pull g hu) hz.fst.fst hz.fst.snd hz.snd

end
#print axioms ports_time
end Count.Profile.Emit.Data
