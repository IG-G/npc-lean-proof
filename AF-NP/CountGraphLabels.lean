import CountBase
import Reduction

/-!
Section 190. For a graph without isolated vertices every ten-element
labelling can be read back from product slots. The local equations
determine both kinds of source, so no additional factors arise there.
-/
namespace Count.GraphLabels
open GraphSlots FourPositions

variable {V E : Type} {g : E → Bool → V}

def Valid (g : E → Bool → V) (a : V → Label) : Prop :=
  ∀ e, component (a (g e false)) = component (a (g e true)) ∧
    colour (a (g e false)) ≠ colour (a (g e true))

abbrev Labelling (g : E → Bool → V) := {a : V → Label // Valid g a}

def role (g : E → Bool → V) (a : V → Label) (o : Occ E) : Action :=
  read (table (a (vertex g o)))

def motion (g : E → Bool → V) (a : V → Label) : Motion E where
  role := role g a
  copy k := role g a k.1
  edgeSource d := z ∘ role g a (d,true) ∘ role g a (d,false)
  copySource k := role g a k.1

theorem diagram (ρ : Rotation g) {a : V → Label} (ok : Valid g a) :
    Diagram ρ.next (motion g a) := by
  have inv (o : Occ E) : Square (role g a o) :=
    (criterion _).mp (labels _).2
  have sq (d : Directed E) : Square ((motion g a).edgeSource d) := by
    obtain ⟨e,j⟩ := d
    have h := (relation _ _).mpr (ok e)
    rw [test, Bool.and_eq_true] at h
    cases j
    · exact (criterion _).mp h.1
    · exact (criterion _).mp h.2
  refine ⟨sq, fun k => inv k.1, ?_, fun k => inv k.1, ?_, inv, inv⟩
  · intro d i
    have e := congrArg back (sq d i)
    simp only [motion, Function.comp_apply, back_z] at e ⊢
    exact e
  · intro o i
    change role g a (ρ.next o) (role g a o i) = i
    rw [show role g a (ρ.next o) = role g a o by rw [role, role, ρ.same]]
    exact inv o i

noncomputable def recovered (g : E → Bool → V) (m : Motion E) (v : V) : Label :=
  tag (row (value g m v))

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
  have cp (k : Copy E) : role g (recovered g m) k.1 = m.copy k := by
    obtain ⟨o,j⟩ := k
    rw [readAt (ρ := ρ) h]
    cases j
    · exact (h.equal o).1.trans (h.equal o).2
    · exact (h.equal o).1
  apply motion_ext (funext (readAt (ρ := ρ) h)) (funext cp)
  · funext d
    simp only [motion, readAt (ρ := ρ) h]
    apply inverse_eq (h.edgeSquare d)
    intro i
    simp [h.edgeTest]
  · funext k
    exact (cp k).trans (inverse_eq (h.copySquare k) (h.copyTest k))

variable (u : Wiring g) (xs : Lift.Cover (Site u.short))

noncomputable def partition (a : Labelling g) :
    Lift.Partitions u.h u.j (number xs part) := by
  have h : Solves u.rotation.next u.wire (act (s := u.short) (motion g a.val)) :=
    (diagram u.rotation a.property).solve
  have bj := (tables u.rotation u.bij u.short).2
  exact ⟨asPerm _ (h.bijective bj), fun i => (number_eq xs part _ _).mpr (h.parts i),
    fun i => (h.eq i).symm⟩

private theorem extractRole (m : Motion E) {s : Port E → Bool} (o : Occ E) :
    (extract (act (s := s) m)).role o = m.role o := by
  obtain ⟨d,j⟩ := o
  cases j <;> rfl

private theorem tagRole (g : E → Bool → V) (a : V → Label) (o : Occ E) :
    tag (row (role g a o)) = a (vertex g o) := by
  have e (r : Row) : row (read r) = r := by cases r; rfl
  rw [role, e, (labels _).1]

/-- Every vertex has a product slot that distinguishes its ten labels. -/
theorem partition_injective (incident : Function.Surjective (vertex g)) :
    Function.Injective (partition u xs) := by
  intro a b e
  apply Subtype.ext
  funext v
  obtain ⟨o,rfl⟩ := incident v
  have r := congrArg (fun x => (extract x.val.f).role o) e
  change (extract (act (s := u.short) (motion g a.val))).role o =
    (extract (act (s := u.short) (motion g b.val))).role o at r
  rw [extractRole, extractRole] at r
  rw [← tagRole g a.val o, ← tagRole g b.val o]
  exact congrArg (fun p => tag (row p)) r

theorem partition_surjective : Function.Surjective (partition u xs) := by
  intro x
  have h : Solves u.rotation.next u.wire x.val.f :=
    ⟨fun i => (number_eq xs part _ _).mp (x.property.1 i),
      fun i => (x.property.2 i).symm⟩
  have forced := h.forced u.rotation.inj (tables u.rotation u.bij u.short).1.1
  have sol : Solves u.rotation.next u.wire (act (s := u.short) (extract x.val.f)) :=
    (congrArg (Solves u.rotation.next u.wire) forced) ▸ h
  have d := equations u.bij.2 sol
  refine ⟨⟨_, recoveredValid (ρ := u.rotation) d⟩, Subtype.ext (Lift.Perm.ext ?_)⟩
  intro i
  change act (motion g (recovered g (extract x.val.f))) i = x.val.f i
  rw [recoveredMotion (ρ := u.rotation) d]
  exact congrFun forced.symm i

/-- Whole-fibre bijection for any wiring of a graph with no isolated vertices. -/
noncomputable def tableIso (l : Lift.Cover E) (incident : Function.Surjective (vertex g)) :
    Iso (Lift.Solutions (Reduction.target l u).table.f Lift.physical) (Labelling g) := by
  classical
  let sites := siteCover l u.short
  have pos : 0 < sites.xs.length := Nat.lt_trans (by decide) (degree_gt l u.short)
  let p := Iso.ofBijective (partition u sites)
    ⟨partition_injective u sites incident, partition_surjective u sites⟩
  let q := Iso.ofBijective _ (Lift.numberedBijection u.h u.j (number sites part)
    sites.xs.length pos sites (.spare false) u.full.2 (number_lt sites part) u.full.1)
  exact (p.trans q).symm

#print axioms recoveredMotion
#print axioms partition_injective
#print axioms partition_surjective
#print axioms tableIso

end Count.GraphLabels
