import ProfileCoreEquations

/-! Exact labelling bijection for the twisted graph. On the graphs
obtained by triangle extension of the network construction every
incident vertex lies in the six-label component. -/
namespace Count.Profile.Core
open FourPositions
open GraphSlots (Motion Directed Occ Copy Rotation vertex Square inverse_eq asPerm)
open GraphLabels (Labelling Valid role recovered extra chooseLabel)
variable {V E : Type} {g : E → Bool → V}

def lab (l : Label) : Six := (colour l, extra l)

def AllSix (g : E → Bool → V) : Prop :=
  ∀ x : Labelling g, ∀ v, component (x.val v) = 0

theorem read_lab {l : Label} (h : component l = 0) : p (lab l) = read (table l) := by
  have e : chooseLabel (colour l) (extra l) = l := by
    revert h
    cases l <;> decide
  rw [p,lab]
  exact congrArg (fun l => read (table l)) e

theorem role_lab (zero : AllSix g) (x : Labelling g) (o : Occ E) :
    role g x.val o = p (lab (x.val (vertex g o))) :=
  (read_lab (zero x _)).symm

def copy (g : E → Bool → V) (a : V → Label) (k : Copy E) : Action :=
  if k.2 then role g a k.1 else D ∘ role g a k.1

def motion (g : E → Bool → V) (a : V → Label) : Motion E where
  role := role g a
  copy := copy g a
  edgeSource d := z ∘ role g a (d,true) ∘ role g a (d,false)
  copySource := copy g a

theorem diagram (ρ : Rotation g) (zero : AllSix g) (x : Labelling g) :
    Diagram ρ.next (motion g x.val) := by
  have plain := GraphLabels.diagram ρ x.property
  have sq (k : Copy E) : Square (copy g x.val k) := by
    intro i
    rw [copy,role_lab zero]
    split
    · exact (involutions _ _).1
    · exact (copy_involution _ _).2
  refine ⟨plain.edgeSquare, sq, plain.edgeTest, sq, ?_, ?_, plain.entering⟩
  · intro o i
    change D (role g x.val (ρ.next o) (role g x.val o i)) = D i
    exact congrArg D (plain.leaving o i)
  · intro o i
    change role g x.val o (D (role g x.val o i)) = D i
    rw [role_lab zero, ← (copy_involution _ _).1, (involutions _ _).1]

variable {ρ : Rotation g} {m : Motion E}

theorem readAt (h : Diagram ρ.next m) (o : Occ E) :
    role g (recovered g m) o = m.role o := by
  rw [role, recovered, h.valueAt (ρ := ρ)]
  exact identify _ (h.roleInv o)

theorem recoveredValid (h : Diagram ρ.next m) : Valid g (recovered g m) := by
  intro e
  apply (relation _ _).mp
  rw [test, Bool.and_eq_true]
  constructor
  · have t := h.directedTest (e,false)
    rw [← readAt (ρ := ρ) h, ← readAt (ρ := ρ) h] at t
    exact t
  · have t := h.directedTest (e,true)
    rw [← readAt (ρ := ρ) h, ← readAt (ρ := ρ) h] at t
    exact t

private theorem motion_ext {m m' : Motion E}
    (r : m.role = m'.role) (c : m.copy = m'.copy)
    (e : m.edgeSource = m'.edgeSource) (s : m.copySource = m'.copySource) : m = m' := by
  cases m
  cases m'
  congr

theorem recoveredMotion (h : Diagram ρ.next m) : motion g (recovered g m) = m := by
  have cp (k : Copy E) : copy g (recovered g m) k = m.copy k := by
    obtain ⟨o,j⟩ := k
    rw [copy,readAt (ρ := ρ) h]
    cases j
    · exact h.first o
    · exact h.second o
  apply motion_ext (funext (readAt (ρ := ρ) h)) (funext cp)
  · funext d
    simp only [motion, readAt (ρ := ρ) h]
    apply inverse_eq (h.edgeSquare d)
    intro i
    simp [h.edgeTest]
  · funext k
    exact (cp k).trans (inverse_eq (h.copySquare k) (h.copyTest k))

variable (ρ : Rotation g) (zero : AllSix g)

noncomputable def solution (a : Labelling g) : Routing.Solutions (core ρ.next) := by
  have h := (diagram ρ zero a).solve
  exact ⟨asPerm _ (h.bijective (tables ρ).2), h.parts, h.eq, h.heads⟩

private theorem extractRole (m : Motion E) (o : Occ E) :
    (extract (act m)).role o = m.role o := by
  obtain ⟨d,j⟩ := o
  cases j <;> rfl

private theorem tagRole (g : E → Bool → V) (a : V → Label) (o : Occ E) :
    tag (row (role g a o)) = a (vertex g o) := by
  have e (r : Row) : row (read r) = r := by cases r; rfl
  rw [role, e, (labels _).1]

/-- Every vertex has a product slot that distinguishes its labels. -/
theorem solution_injective (incident : Function.Surjective (vertex g)) :
    Function.Injective (solution ρ zero) := by
  intro a b e
  apply Subtype.ext
  funext v
  obtain ⟨o,rfl⟩ := incident v
  have r := congrArg (fun x => (extract x.val.f).role o) e
  change (extract (act (motion g a.val))).role o =
    (extract (act (motion g b.val))).role o at r
  rw [extractRole, extractRole] at r
  rw [← tagRole g a.val o, ← tagRole g b.val o]
  exact congrArg (fun p => tag (row p)) r

theorem solution_surjective : Function.Surjective (solution ρ zero) := by
  intro x
  have h : Solves ρ.next x.val.f := ⟨x.property.1,x.property.2.1,x.property.2.2⟩
  have forced := h.forced ρ.inj (tables ρ).1.1
  have sol : Solves ρ.next (act (extract x.val.f)) :=
    (congrArg (Solves ρ.next) forced) ▸ h
  have d := equations sol
  refine ⟨⟨_, recoveredValid (ρ := ρ) d⟩, Subtype.ext (Lift.Perm.ext ?_)⟩
  intro i
  change act (motion g (recovered g (extract x.val.f))) i = x.val.f i
  rw [recoveredMotion (ρ := ρ) d]
  exact congrFun forced.symm i

noncomputable def labelIso (incident : Function.Surjective (vertex g)) :
    Iso (Labelling g) (Routing.Solutions (core ρ.next)) :=
  Iso.ofBijective (solution ρ zero)
    ⟨solution_injective ρ zero incident, solution_surjective ρ zero⟩

theorem triangle_incident {I : Type} {r : I → E}
    (incident : Function.Surjective (vertex g)) (onto : Function.Surjective r) :
    Function.Surjective (vertex (triangles g r)) := by
  rintro (v | i)
  · obtain ⟨⟨⟨e,j⟩,k⟩,rfl⟩ := incident v
    obtain ⟨i,rfl⟩ := onto e
    exact ⟨(((i,.left),j),k), by cases j <;> cases k <;> rfl⟩
  · exact ⟨(((i,.right),false),false),rfl⟩

include zero in
theorem triangle_zero {I : Type} {r : I → E} (onto : Function.Surjective r) :
    AllSix (triangles g r) := by
  intro x
  let base : Labelling g := ⟨fun v => x.val (.inl v),fun e => by
    obtain ⟨i,rfl⟩ := onto e
    exact x.property (i,.left)⟩
  rintro (v | i)
  · exact zero base v
  · exact (x.property (i,.right)).1.trans (zero base _)

open TreeTime GraphSAT
section
variable {T : Nat} (a : Net) (r : Fin T → Edge (formula a).V (formula a).Q)
  (onto : Function.Surjective r)

include onto in
theorem decorated_zero : AllSix (triangles (graph (formula a).f) r) :=
  triangle_zero (fun x => GraphLabels.component_zero x.property) onto

noncomputable def decoratedIso (ρ : Rotation (triangles (graph (formula a).f) r)) :
    Iso (Decorated a r) (Routing.Solutions (core ρ.next)) :=
  labelIso ρ (decorated_zero a r onto)
    (triangle_incident (GraphLabels.incident _) onto)
end

#print axioms diagram
#print axioms recoveredMotion
#print axioms labelIso
#print axioms decoratedIso
end Count.Profile.Core
