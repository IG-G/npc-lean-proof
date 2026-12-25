import GraphSlots

/-!
Sections 170-173 and the singleton argument in Section 175.
A solution on the public tables is decoded directly from its values
at labelled points. No slot action is an assumption on the solution.
-/
namespace GraphSlots
open FourPositions Completion Point Slot
variable {V E : Type} {g : E → Bool → V} {s : Port E → Bool}
  {n : Occ E → Occ E} {w : Port E → Port E}

structure Solves (n : Occ E → Occ E) (w : Port E → Port E) (x : Site s → Site s) : Prop where
  parts : ∀ i, part (x i) = part i
  eq : ∀ i, x (x (H n w (x i))) = J n w i

/-- An explicit permutation solution at the partition stage. -/
def Feasible (n : Occ E → Occ E) (w : Port E → Port E) (s : Port E → Bool) : Prop :=
  ∃ x : Site s → Site s, Bijective x ∧ Solves n w x

structure Motion (E : Type) where
  role : Occ E → Action
  copy : Copy E → Action
  edgeSource : Directed E → Action
  copySource : Copy E → Action

def act (m : Motion E) : Site s → Site s
  | .prod d A i => .prod d B (m.role (d,false) i)
  | .prod d B i => .prod d C (m.role (d,true) i)
  | .prod d C i => .prod d D i
  | .prod d D i => .prod d A i
  | .dup k a i => .dup k b (m.copy k i)
  | .dup k b i => .dup k c i
  | .dup k c i => .dup k a i
  | .es d i => .es d (m.edgeSource d i)
  | .cs k i => .cs k (m.copySource k i)
  | .spare u => .spare (!u)
  | .first p => .first p
  | .middle p h => .middle p h
  | .last p => .last p

def index : Site s → Point
  | .prod _ _ i | .dup _ _ i | .es _ i | .cs _ i => i
  | _ => A

def extract (x : Site s → Site s) : Motion E where
  role o := fun i => index (x (.prod o.1 (if o.2 then B else A) i))
  copy k := fun i => index (x (.dup k a i))
  edgeSource d := fun i => index (x (.es d i))
  copySource k := fun i => index (x (.cs k i))

namespace Solves
variable {x : Site s → Site s} (h : Solves n w x)

include h

theorem bijective (bj : Bijective (J (s := s) n w)) : Bijective x := by
  constructor
  · intro i j e
    apply bj.1
    rw [← h.eq, ← h.eq, e]
  · intro i
    obtain ⟨j,rfl⟩ := bj.2 i
    exact ⟨x (H n w (x j)), h.eq j⟩

theorem pair (i : Site s) : part (H n w (x i)) = part (J n w i) := by
  rw [← h.eq, h.parts, h.parts]

theorem fixedFirst (p : Port E) : x (.first p) = .first p := by
  have e := h.parts (.first p)
  generalize x (.first p) = y at *
  cases y <;> simp [part] at *
  exact e

theorem fixedMiddle (p : Port E) (u : s p = false) : x (.middle p u) = .middle p u := by
  have e := h.parts (.middle p u)
  generalize x (.middle p u) = y at *
  cases y <;> simp [part] at *
  subst_vars
  rfl

theorem fixedLast (p : Port E) : x (.last p) = .last p := by
  have e := h.parts (.last p)
  generalize x (.last p) = y at *
  cases y <;> simp [part] at *
  exact e

/-- The first singleton forces the individual unmarked arrows of x. -/
theorem tails (hi : Function.Injective (H (s := s) n w)) (p : Port E) :
    x (tailJ p) = tailH p := by
  apply hi
  rw [H_tail]
  have e := h.pair (tailJ p)
  rw [J_tail] at e
  generalize H n w (x (tailJ p)) = y at *
  cases y <;> simp [part] at *
  exact e

/-- The last singleton forces the individual unmarked arrows of x². -/
theorem heads (hw : Function.Surjective w) (p : Port E) :
    x (x (headH p)) = headJ p := by
  obtain ⟨q,rfl⟩ := hw p
  have e := h.eq (.last q)
  rwa [h.fixedLast, H, J] at e

theorem product (hn : Function.Injective n) (d : Directed E) (j : Bool) (i : Point) :
    x (.prod d (if j then B else A) i) =
      .prod d (if j then C else B) ((extract x).role (d,j) i) := by
  have e := h.parts (.prod d (if j then B else A) i)
  have f := h.pair (.prod d (if j then B else A) i)
  simp only [extract]
  generalize x (.prod d (if j then B else A) i) = y at *
  cases y <;> simp [part] at e
  subst_vars
  rename_i t l
  cases t <;> cases j <;> simp [H, J, part, index] at f ⊢
  all_goals have := hn f; simp at this

theorem duplicate (k : Copy E) (i : Point) :
    x (.dup k a i) = .dup k b ((extract x).copy k i) := by
  have e := h.parts (.dup k a i)
  have f := h.pair (.dup k a i)
  simp only [extract]
  generalize x (.dup k a i) = y at *
  cases y <;> simp [part] at e
  subst_vars
  rename_i k t l
  obtain ⟨⟨d,u⟩,j⟩ := k
  cases t <;> cases u <;> cases j <;> simp [H, J, part, intoJ, intoH, index] at f ⊢

theorem edgeSource (d : Directed E) (i : Point) :
    x (.es d i) = .es d ((extract x).edgeSource d i) := by
  have e := h.parts (.es d i)
  simp only [extract]
  generalize x (.es d i) = y at *
  cases y <;> simp [part] at e
  subst_vars
  rfl

theorem copySource (k : Copy E) (i : Point) :
    x (.cs k i) = .cs k ((extract x).copySource k i) := by
  have e := h.parts (.cs k i)
  simp only [extract]
  generalize x (.cs k i) = y at *
  cases y <;> simp [part] at e
  subst_vars
  rfl

theorem forced (hn : Function.Injective n) (hi : Function.Injective (H (s := s) n w)) :
    x = act (extract x) := by
  funext y
  cases y with
  | prod d t i =>
    cases t with
    | A => exact h.product hn d false i
    | B => exact h.product hn d true i
    | C => exact h.tails hi (.prod d true i)
    | D => exact h.tails hi (.prod d false i)
  | dup k t i =>
    cases t with
    | a => exact h.duplicate k i
    | b => exact h.tails hi (.dup k true i)
    | c => exact h.tails hi (.dup k false i)
  | es d i => exact h.edgeSource d i
  | cs k i => exact h.copySource k i
  | spare u => cases u <;> first | exact h.tails hi (.spare false) | exact h.tails hi (.spare true)
  | first p => exact h.fixedFirst p
  | middle p u => exact h.fixedMiddle p u
  | last p => exact h.fixedLast p

end Solves

def Square (p : Action) : Prop := ∀ i, p (p i) = i

/-- All constraints remaining after the slot correspondences. -/
structure Diagram (n : Occ E → Occ E) (m : Motion E) : Prop where
  edgeSquare : ∀ d, Square (m.edgeSource d)
  copySquare : ∀ k, Square (m.copySource k)
  edgeTest : ∀ d i, m.role (d,true) (m.role (d,false) (m.edgeSource d i)) = back i
  copyTest : ∀ k i, m.copy k (m.copySource k i) = i
  leaving : ∀ o i, m.copy (n o,false) (m.role o i) = i
  between : ∀ o i, m.copy (o,true) (m.copy (o,false) i) = i
  entering : ∀ o i, m.role o (m.copy (o,true) i) = i

theorem equations {m : Motion E} (hw : Function.Surjective w)
    (h : Solves n w (act (s := s) m)) : Diagram n m := by
  constructor
  · intro d i
    exact congrArg index (h.heads hw (.prod d true i))
  · intro k i
    exact congrArg index (h.heads hw (.dup k true i))
  · intro d i
    exact congrArg index (h.eq (.es d i))
  · intro k i
    exact congrArg index (h.eq (.cs k i))
  · rintro ⟨d,j⟩ i
    cases j
    · exact congrArg index (h.eq (.prod d A i))
    · exact congrArg index (h.eq (.prod d B i))
  · intro o i
    exact congrArg index (h.eq (.dup (o,false) a i))
  · rintro ⟨d,j⟩ i
    cases j
    · exact congrArg index (h.eq (.dup ((d,false),true) a i))
    · exact congrArg index (h.eq (.dup ((d,true),true) a i))

theorem Diagram.solve {m : Motion E} (h : Diagram n m) :
    Solves n w (act (s := s) m) := by
  constructor
  · intro i
    cases i with
    | prod d t i | dup d t i => cases t <;> rfl
    | _ => rfl
  · intro y
    cases y with
    | prod d t i =>
      cases t <;> simp [H, J, act, h.leaving]
    | dup k t i =>
      obtain ⟨⟨d,j⟩,u⟩ := k
      cases t <;> cases u <;> cases j <;>
        simp [H, J, act, intoH, intoJ, h.between, h.entering]
    | es d i => simp [H, J, act, h.edgeTest]
    | cs k i => simp [H, J, act, h.copyTest]
    | first p => cases e : s p <;> simp [H, J, act, second, e]
    | last p =>
      simp only [H, J, act]
      cases w p with
      | prod d t i =>
        cases t <;> simp [headH, headJ, h.edgeSquare d i]
      | dup k t i =>
        cases t <;> simp [headH, headJ, h.copySquare k i]
      | spare u => cases u <;> rfl
    | _ => rfl

/-- A square-one source turns an inverse equation into equality. -/
theorem inverse_eq {p q : Action} (hp : Square p) (e : ∀ i, q (p i) = i) : q = p :=
  funext fun i => by simpa only [hp i] using e (p i)

namespace Diagram
variable {m : Motion E} (h : Diagram n m)
include h

theorem copyInv (k : Copy E) : Square (m.copy k) := by
  rw [inverse_eq (h.copySquare k) (h.copyTest k)]
  exact h.copySquare k

theorem equal (o : Occ E) : m.role o = m.copy (o,true) ∧ m.copy (o,true) = m.copy (o,false) :=
  ⟨inverse_eq (h.copyInv _) (h.entering o), inverse_eq (h.copyInv _) (h.between o)⟩

theorem roleInv (o : Occ E) : Square (m.role o) := by
  rw [(h.equal o).1]
  exact h.copyInv _

theorem propagate (o : Occ E) : m.role (n o) = m.role o := by
  rw [(h.equal (n o)).1, (h.equal (n o)).2]
  exact inverse_eq (h.roleInv o) (h.leaving o)

theorem agree (o o' : Occ E) (path : Reach n o o') : m.role o = m.role o' := by
  induction path with
  | refl => rfl
  | step _ ih => exact ih.trans (h.propagate _).symm

theorem directedTest (d : Directed E) :
    squareOne (z ∘ m.role (d,true) ∘ m.role (d,false)) = true := by
  have e : z ∘ m.role (d,true) ∘ m.role (d,false) = m.edgeSource d := by
    apply inverse_eq (h.edgeSquare d)
    intro i
    simp [h.edgeTest]
  rw [e]
  exact (criterion _).mpr (h.edgeSquare d)

end Diagram

/-- Choose one role per incident vertex and use identity at isolated vertices. -/
noncomputable def value (g : E → Bool → V) (m : Motion E) (v : V) : Action := by
  classical
  exact if h : ∃ o, vertex g o = v then m.role (Classical.choose h) else id

theorem Diagram.valueAt {ρ : Rotation g} {m : Motion E}
    (h : Diagram ρ.next m) (o : Occ E) : value g m (vertex g o) = m.role o := by
  have ex : ∃ j, vertex g j = vertex g o := ⟨o,rfl⟩
  rw [value, dite_eq_left ex]
  exact h.agree _ o (ρ.cycle _ _ (Classical.choose_spec ex))

theorem Diagram.colour {ρ : Rotation g} {m : Motion E}
    (h : Diagram ρ.next m) : Colourable g := by
  refine ⟨fun v => FourPositions.colour (tag (row (value g m v))), ?_⟩
  intro e
  have a : value g m (g e false) = m.role ((e,false),false) :=
    h.valueAt (ρ := ρ) ((e,false),false)
  have b' : value g m (g e true) = m.role ((e,false),true) :=
    h.valueAt (ρ := ρ) ((e,false),true)
  dsimp only
  rw [a, b']
  apply colourable _ _ (h.roleInv _) (h.roleInv _)
  rw [test, Bool.and_eq_true]
  refine ⟨h.directedTest (e,false), ?_⟩
  have e₁ := h.agree _ _ (ρ.cycle ((e,false),false) ((e,true),true) rfl)
  have e₂ := h.agree _ _ (ρ.cycle ((e,false),true) ((e,true),false) rfl)
  rw [e₁, e₂]
  exact h.directedTest (e,true)

def paint (g : E → Bool → V) (col : V → Colour) (o : Occ E) : Action :=
  read (table (representative (col (vertex g o))))

def encode (g : E → Bool → V) (col : V → Colour) : Motion E where
  role := paint g col
  copy k := paint g col k.1
  edgeSource d := z ∘ paint g col (d,true) ∘ paint g col (d,false)
  copySource k := paint g col k.1

theorem paintSquare (g : E → Bool → V) (col : V → Colour) (o : Occ E) :
    Square (paint g col o) :=
  (criterion _).mp (labels _).2

theorem encodeDiagram (ρ : Rotation g) {col : V → Colour}
    (ok : ∀ e, col (g e false) ≠ col (g e true)) :
    Diagram ρ.next (encode g col) := by
  have sq (d : Directed E) : Square ((encode g col).edgeSource d) := by
    have ne : col (vertex g (d,false)) ≠ col (vertex g (d,true)) := by
      obtain ⟨e,j⟩ := d
      cases j
      · exact ok e
      · exact fun h => ok e h.symm
    exact (criterion _).mp (Bool.and_eq_true _ _ |>.mp ((triangle _ _).mpr ne)).1
  constructor
  · exact sq
  · exact fun k => paintSquare g col k.1
  · intro d i
    have e := congrArg back (sq d i)
    simp only [encode, Function.comp_apply, back_z] at e ⊢
    exact e
  · exact fun k => paintSquare g col k.1
  · intro o i
    have e : paint g col (ρ.next o) = paint g col o := by rw [paint, paint, ρ.same]
    change paint g col (ρ.next o) (paint g col o i) = i
    rw [e]
    exact paintSquare g col o i
  · exact paintSquare g col
  · exact paintSquare g col

/-- Exact graph-level equivalence on any completion of the indicated form.
No assumption on x besides the partition equation and part preservation is
needed in the reverse implication, even for the extraction of its bijectivity. -/
theorem graph_iff (ρ : Rotation g) (hw : Bijective w) (s : Port E → Bool) :
    Colourable g ↔ Feasible ρ.next w s := by
  obtain ⟨bh,bj⟩ := tables ρ hw s
  constructor
  · rintro ⟨col,h⟩
    have equ : Solves ρ.next w (act (s := s) (encode g col)) := (encodeDiagram ρ h).solve
    exact ⟨_, equ.bijective bj, equ⟩
  · rintro ⟨x,_,h⟩
    have equ : Solves ρ.next w (act (s := s) (extract x)) := by
      exact (congrArg (Solves ρ.next w) (h.forced ρ.inj bh.1)) ▸ h
    exact Diagram.colour (ρ := ρ) (equations hw.2 equ)

#print axioms Solves.forced
#print axioms equations
#print axioms Diagram.solve
#print axioms graph_iff

end GraphSlots
