import Decode
import Labels
import GraphReduction

/-! Composition of Sections 170–189 on the prescribed physical cycle.
For every valid public wiring, graph colourability is equivalent to
unrestricted membership for a table on Fin n. Wiring existence and
the bound on n are proved separately. The selection by classical
choice does not provide a verified time bound for constructing it.
-/
namespace Reduction
open Lift GraphSlots

variable {I V E : Type} {n : Nat}

/-- The final decision predicate has no graph, partition or genus argument. -/
def Reached (C : Perm (Fin n)) : Prop :=
  ∃ R : Perm (Fin n), ∀ i, C.f i = R.f (R.f (physical (R.f i)))

/-- The raw certificate contains two tables. Check both inverse
identities at every index, so neither input table is trusted. -/
def verify (C r back : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun i =>
    decide (r (back i) = i ∧ back (r i) = i ∧
      C i = r (r (physical (r i)))))

theorem checkCertificate (C : Perm (Fin n)) :
    Reached C ↔ ∃ r back, verify C.f r back = true := by
  constructor
  · rintro ⟨R,eq⟩
    refine ⟨R.f, R.g, List.all_eq_true.mpr ?_⟩
    intro i _
    exact decide_eq_true ⟨R.right i,R.left i,eq i⟩
  · rintro ⟨r,back,ok⟩
    have row (i : Fin n) := of_decide_eq_true
      (List.all_eq_true.mp ok i (List.mem_finRange i))
    exact ⟨⟨r,back,fun i => (row i).2.1,fun i => (row i).1⟩,fun i => (row i).2.2⟩

theorem partition [DecidableEq I] (H J : Perm I) (parts : I → Nat)
    (l : Cover I) (anchor : I) (pos : 0 < l.xs.length)
    (bound : ∀ i, parts i < l.xs.length) (h : Lift.Full H.f)
    (hj : Lift.Full (fun i => H.f (J.f i))) :
    let s := Lift.encode H J parts l.xs.length pos
    (∃ x : Perm I, (∀ i, parts (x.f i) = parts i) ∧
      ∀ i, J.f i = x.f (x.f (H.f (x.f i)))) ↔ Reached (s.output l anchor hj) := by
  let s := Lift.encode H J parts l.xs.length pos
  refine Iff.trans ?_ (s.relabel l anchor hj)
  constructor
  · rintro ⟨x, same, prod⟩
    exact (Lift.forward H J parts l.xs.length pos hj x same prod).2
  · rintro ⟨R,eq⟩
    exact Lift.reverse H J parts l.xs.length pos bound l h R eq

structure Target where
  degree : Nat
  positive : 0 < degree
  table : Perm (Fin degree)

/-- A table lists images in order, starting at index zero. -/
def tableEntries (t : Target) : List Nat :=
  List.ofFn (fun i => (t.table.f i).val)

theorem tableEntries_length (t : Target) : (tableEntries t).length = t.degree :=
  List.length_ofFn

theorem tableEntries_get (t : Target) (i : Fin t.degree) :
    (tableEntries t)[i.val]'(by rw [tableEntries_length]; exact i.isLt) = (t.table.f i).val :=
  List.getElem_ofFn _

def limit (edges : Nat) := 612 * (408 * edges + 8) * (408 * edges + 8)

variable {g : E → Bool → V}

/-- One fixed public table for each graph, edge ordering and valid wiring. -/
noncomputable def target (l : Cover E) (u : Wiring g) : Target := by
  classical
  let xs := siteCover l u.short
  let pos : 0 < xs.xs.length := Nat.lt_trans (by decide) (degree_gt l u.short)
  let s := Lift.encode u.h u.j (number xs part) xs.xs.length pos
  let anchor : Site u.short := .spare false
  exact ⟨(s.cover xs).xs.length, List.length_pos_of_mem ((s.cover xs).all (.A anchor)),
    s.output xs anchor u.full.2⟩

theorem forEveryWiring (l : Cover E) (u : Wiring g) :
    (target l u).degree ≤ limit l.xs.length ∧
    (Colourable g ↔ Reached (target l u).table) := by
  classical
  let xs := siteCover l u.short
  have pos : 0 < xs.xs.length := Nat.lt_trans (by decide) (degree_gt l u.short)
  constructor
  · have a := Chart.degree_bound u.h u.j (number xs part) xs.xs.length pos
      (number_lt xs part) xs rfl
    have b := degree_le l u.short
    exact Nat.le_trans a (Nat.mul_le_mul (Nat.mul_le_mul_left 612 b) b)
  · exact (u.correct xs).trans
      (partition u.h u.j (number xs part) xs (.spare false) pos (number_lt xs part)
        u.full.1 u.full.2)

noncomputable def graph (g : E → Bool → V) (l : Cover E) : Target :=
  target l (GraphSlots.compile g l)

/-- Semantic correctness, including the case of zero edges. -/
theorem graph_iff (g : E → Bool → V) (l : Cover E) :
    let y := graph g l
    y.degree ≤ limit l.xs.length ∧
    ((∃ c : V → FourPositions.Colour, ∀ e, c (g e false) ≠ c (g e true)) ↔
      ∃ R : Perm (Fin y.degree), ∀ i,
        y.table.f i = R.f (R.f (physical (R.f i)))) :=
  forEveryWiring l (GraphSlots.compile g l)

#print axioms checkCertificate
#print axioms partition
#print axioms forEveryWiring
#print axioms graph_iff
#print axioms tableEntries
#print axioms tableEntries_length
#print axioms tableEntries_get

end Reduction
