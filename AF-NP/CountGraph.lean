import CountGraphLabels
import GraphSAT

/-!
Sections 190–191. Every vertex of the SAT graph belongs to a triangle,
including the signs of each unused variable. This excludes the two
isolated edges of the label relation, leaving two labels per colour.
-/
namespace Count
open GraphSAT GraphSlots FourPositions
variable {V C : Type}

namespace GraphLabels
open Pos

private theorem onTriangle (f : Formula V C) (v : Vertex V C) :
    ∃ t : Pos → Vertex V C, (∀ j, ∃ e, graph f e = side t j) ∧ ∃ i, t i = v := by
  rcases v with i | (⟨n,b⟩ | ⟨q,i⟩)
  · exact ⟨palette, fun j => ⟨.inl j,rfl⟩, i,rfl⟩
  · refine ⟨pair n, fun j => ⟨.inr (.inl (n,j)),rfl⟩, ?_⟩
    cases b
    · exact ⟨left,rfl⟩
    · exact ⟨mid,rfl⟩
  · exact ⟨corner q, fun j => ⟨.inr (.inr ((q,j),false)),rfl⟩, i,rfl⟩

theorem incident (f : Formula V C) : Function.Surjective (vertex (graph f)) := by
  intro v
  obtain ⟨t,sides,i,rfl⟩ := onTriangle f v
  obtain ⟨e,h⟩ := sides i
  exact ⟨((e,false),false),congrFun h false⟩

theorem component_zero {f : Formula V C} {a : Vertex V C → Label}
    (h : Valid (graph f) a) (v : Vertex V C) : component (a v) = 0 := by
  obtain ⟨t,sides,i,rfl⟩ := onTriangle f v
  have along (j : Pos) :
      component (a (t j)) = component (a (t (next j))) ∧
      colour (a (t j)) ≠ colour (a (t (next j))) := by
    obtain ⟨e,eq⟩ := sides j
    have ok := h e
    rw [eq] at ok
    exact ok
  have same (j : Pos) : component (a (t j)) = component (a (t left)) := by
    cases j
    · rfl
    · exact (along left).1.symm
    · exact (along right).1
  have tri : triangleOK (fun j => colour (a (t j))) :=
    ⟨(along left).2,(along mid).2,(along right).2⟩
  have yellow (l : Label) : Colour.yellow = colour l → component l = 0 := by
    cases l <;> decide
  rw [same i]
  rcases exhaust _ tri .yellow with eq | eq | eq
  · exact yellow _ eq
  · exact (same mid).symm.trans (yellow _ eq)
  · exact (same right).symm.trans (yellow _ eq)

/-- The pointwise version keeps the colouring fixed in both directions. -/
private theorem proper_iff_edges (f : Formula V C) (p : Vertex V C → Colour) :
    Proper f p ↔ ∀ e, p (graph f e false) ≠ p (graph f e true) := by
  constructor
  · intro h
    rintro (i | (⟨n,i⟩ | ⟨⟨q,i⟩,j⟩))
    · exact (allSides _ _).mpr h.names i
    · exact (allSides _ _).mpr (h.signs n) i
    · cases j
      · exact (allSides _ _).mpr (h.tris q) i
      · exact h.avoid q i
  · intro h
    exact ⟨(allSides _ _).mp (fun i => h (.inl i)),
      fun n => (allSides _ _).mp (fun i => h (.inr (.inl (n,i)))),
      fun q => (allSides _ _).mp (fun i => h (.inr (.inr ((q,i),false)))),
      fun q i => h (.inr (.inr ((q,i),true)))⟩

def chooseLabel : Colour → Bool → Label
  | .red, false => .unit
  | .red, true => .half
  | .blue, false => .bd
  | .blue, true => .ac
  | .yellow, false => .abcd
  | .yellow, true => .adbc

def extra : Label → Bool
  | .half | .ac | .adbc => true
  | _ => false

private theorem splitLabel (c : Colour) (b : Bool) :
    component (chooseLabel c b) = 0 ∧ colour (chooseLabel c b) = c ∧
      extra (chooseLabel c b) = b := by
  cases c <;> cases b <;> decide

private theorem joinLabel (l : Label) :
    component l = 0 → chooseLabel (colour l) (extra l) = l := by
  cases l <;> decide

def colourIso (f : Formula V C) :
    Iso (Labelling (graph f))
      ({p : Vertex V C → Colour // Proper f p} × (Vertex V C → Bool)) where
  toFun a :=
    (⟨colour ∘ a.val, (proper_iff_edges f _).mpr (fun e => (a.property e).2)⟩,
      extra ∘ a.val)
  invFun x := ⟨fun v => chooseLabel (x.1.val v) (x.2 v), by
    intro e
    have h := (proper_iff_edges f _).mp x.1.property e
    rw [(splitLabel _ _).1, (splitLabel _ _).1, (splitLabel _ _).2.1, (splitLabel _ _).2.1]
    exact ⟨rfl,h⟩⟩
  left a := Subtype.ext (funext fun v => joinLabel _ (component_zero a.property v))
  right x := Prod.ext (Subtype.ext (funext fun _ => (splitLabel _ _).2.1))
    (funext fun _ => (splitLabel _ _).2.2)

#print axioms component_zero
#print axioms colourIso
end GraphLabels

/-- For each named proper colouring of the SAT graph there is one independent
bit per vertex, with no additional multiplicity in the numbered table. -/
noncomputable def graphIso (f : Formula V C) (l : Lift.Cover (Edge V C))
    (u : Wiring (graph f)) :
    Iso (Lift.Solutions (Reduction.target l u).table.f Lift.physical)
      ({p : Vertex V C → Colour // Proper f p} × (Vertex V C → Bool)) :=
  (GraphLabels.tableIso u l (GraphLabels.incident f)).trans (GraphLabels.colourIso f)

#print axioms graphIso
end Count
