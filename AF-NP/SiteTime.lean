import SiteRows

/-! Generating the chart input from the graph and its common wiring.
The order of the four blocks of old sites, the two spare sites and
the variable strings agrees exactly with siteCover. The first occurrence
of a part in that list supplies its number. -/
namespace TreeTime
open GraphSlots
variable {X : Type} {e : X → D} (a : X → Graph) (w : ∀ x, Wiring (a x).g)

namespace Graph

theorem rawSites (h : P e (fun x => (a x).code))
    (hw : P e (fun x => (a x).wiring (a x).port (w x))) :
    P e (fun x => D.list ((siteCover (a x).l (w x).short).xs.map ((a x).raw (w x)))) := by
  have directed := P.cross (fun x => (a x).edge) (fun _ => Key.bits)
    (fun x => (a x).l) (fun _ => bits) h.fst (P.const e _)
  have copies := copy_time a h
  have pt := P.const e (Key.point.pack points.xs)
  have sl := P.const e (Key.slot.pack slots.xs)
  have es := P.cross _ (fun _ => Key.point) _ (fun _ => points) directed pt
  have cs := P.cross _ (fun _ => Key.point) _ (fun _ => points) copies pt
  have product := P.cross _ (fun _ => Key.point) _ (fun _ => points) es pt
  have copy := P.cross _ (fun _ => Key.point) _ (fun _ => points)
    (P.cross _ (fun _ => Key.slot) _ (fun _ => slots) copies sl) pt
  simp only [siteCover,List.map_append,List.map_map,List.map_cons,List.map_flatMap,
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
  apply P.append
  · apply P.map _ _ _ cs
    intro Y g u z _ hz
    exact copySrcRow (a ∘ g) (fun y => w (g y)) (fun y => (z y).1)
      (fun y => (z y).2) hz.fst hz.snd
  refine (spareRow a w false).pair ((spareRow a w true).pair ?_)
  apply P.flatMap (fun x => (a x).ps.xs) (fun x => (a x).port.code) _ (port_time a h)
  intro Y g u p hu hp
  exact stringRows (a ∘ g) (fun y => w (g y)) p (hw.pull g hu) hp

end Graph

private theorem keyNumber {I B : Type} (l : Lift.Cover I) (part : I → B) (k : Key B) (i : I) :
    (l.xs.map (fun j => k (part j))).idxOf (k (part i)) = number l part i := by
  classical
  have eq := k.idxOf_map (l.xs.map part) (part i)
  rw [List.map_map] at eq
  exact eq

theorem chart_time (h : P e (fun x => (a x).code))
    (hw : P e (fun x => (a x).wiring (a x).port (w x))) :
    ∃ k : ∀ x, Key (Site (w x).short),
      P e (fun x => ((a x).chart (w x) (k x)).code) := by
  let k (x) := (a x).site (w x).short
  let l (x) := siteCover (a x).l (w x).short
  let block (x) (i : Site (w x).short) := (a x).partKey (part i)
  have raw := Graph.rawSites a w h hw
  have parts := P.map (fun x => (l x).xs) (fun x => (a x).raw (w x)) block raw
    (fun _ _ _ _ hi => hi.snd.snd.snd)
  refine ⟨k,(P.const e (.pair (.num 4) (.bit false))).pair ?_⟩
  apply P.map (fun x => (l x).xs) (fun x => (a x).raw (w x))
    (fun x i => .pair (k x i) (.pair (k x ((w x).h.f i))
      (.pair (k x ((w x).j.f i)) (.num (number (l x) part i))))) raw
  intro Y g u i hu hi
  refine hi.fst.row hi.snd.fst hi.snd.snd.fst ?_
  refine ((parts.pull g hu).idxOf hi.snd.snd.snd).cast ?_
  intro y
  exact congrArg D.num (keyNumber (l (g y)) part (a (g y)).partKey (i y))

#print axioms chart_time
end TreeTime
