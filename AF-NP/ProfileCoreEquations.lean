import ProfileCore

/-! Local equations on the open twisted graph. Individual exits force
the unmarked slot actions and the entrance equations fix the source
squares. The first copy of each pair carries a half turn. -/
namespace Count.Profile.Core
open FourPositions Completion Point GraphSlots.Slot
open GraphSlots (Motion Directed Occ Copy Rotation vertex back z_back back_z
  Square inverse_eq value asPerm)
open Routing (close)
variable {V E : Type} {g : E → Bool → V} {n : Occ E → Occ E}

structure Solves (n : Occ E → Occ E) (x : Site E → Site E) : Prop where
  parts : ∀ i, part (x i) = part i
  eq : ∀ i, Sum.map (x ∘ x) id (H n (x i)) = J n i
  heads : ∀ p, x (x (headH p)) = headJ p

def act (m : Motion E) : Site E → Site E
  | .prod d A i => .prod d B (m.role (d,false) i)
  | .prod d B i => .prod d C (m.role (d,true) i)
  | .prod d C i => .prod d Point.D i
  | .prod d Point.D i => .prod d A i
  | .dup k a i => .dup k b (m.copy k i)
  | .dup k b i => .dup k c i
  | .dup k c i => .dup k a i
  | .es d i => .es d (m.edgeSource d i)
  | .cs k i => .cs k (m.copySource k i)

def index : Site E → Point
  | .prod _ _ i | .dup _ _ i | .es _ i | .cs _ i => i

def extract (x : Site E → Site E) : Motion E where
  role o := fun i => index (x (.prod o.1 (if o.2 then B else A) i))
  copy k := fun i => index (x (.dup k a i))
  edgeSource d := fun i => index (x (.es d i))
  copySource k := fun i => index (x (.cs k i))

namespace Solves
variable {x : Site E → Site E} (h : Solves n x)
include h

theorem bijective (bj : Bijective (close (J n) headJ)) : Bijective x := by
  constructor
  · intro i j e
    suffices Sum.inl (β := Port E) i = .inl j from Sum.inl.inj this
    apply bj.1
    change J n i = J n j
    rw [← h.eq, ← h.eq, e]
  · intro i
    obtain ⟨j,e⟩ := bj.2 (.inl i)
    rcases j with j | p
    · change J n j = .inl i at e
      rw [← h.eq] at e
      cases d : H n (x j) with
      | inl k =>
        rw [d] at e
        exact ⟨x k, Sum.inl.inj e⟩
      | inr p => simp [d] at e
    · change Sum.inl (β := Port E) (headJ p) = .inl i at e
      exact ⟨x (headH p), (h.heads p).trans (Sum.inl.inj e)⟩

theorem pair (i : Site E) :
    Sum.map part id (H n (x i)) = Sum.map part id (J n i) := by
  rw [← h.eq]
  cases H n (x i) <;> simp [h.parts]

theorem tails (hi : Function.Injective (close (H n) headH)) (p : Port E) :
    x (tailJ p) = tailH p := by
  apply Sum.inl.inj (β := Port E)
  apply hi
  change H n (x (tailJ p)) = H n (tailH p)
  rw [H_tail]
  have e := h.eq (tailJ p)
  rw [J_tail] at e
  generalize H n (x (tailJ p)) = y at *
  cases y <;> simp at *
  exact e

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

theorem forced (hn : Function.Injective n) (hi : Function.Injective (close (H n) headH)) :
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

end Solves

/-- All constraints remaining after the slot correspondences. -/
structure Diagram (n : Occ E → Occ E) (m : Motion E) : Prop where
  edgeSquare : ∀ d, Square (m.edgeSource d)
  copySquare : ∀ k, Square (m.copySource k)
  edgeTest : ∀ d i, m.role (d,true) (m.role (d,false) (m.edgeSource d i)) = back i
  copyTest : ∀ k i, m.copy k (m.copySource k i) = i
  leaving : ∀ o i, m.copy (n o,false) (m.role o i) = Profile.D i
  between : ∀ o i, m.copy (o,true) (m.copy (o,false) i) = Profile.D i
  entering : ∀ o i, m.role o (m.copy (o,true) i) = i

def ix : Site E ⊕ Port E → Point := Sum.elim index (fun _ => A)

theorem equations {m : Motion E} (h : Solves n (act m)) : Diagram n m := by
  constructor
  · intro d i
    exact congrArg index (h.heads (.prod d true i))
  · intro k i
    exact congrArg index (h.heads (.dup k true i))
  · intro d i
    exact congrArg ix (h.eq (.es d i))
  · intro k i
    exact congrArg ix (h.eq (.cs k i))
  · rintro ⟨d,j⟩ i
    cases j
    · exact congrArg ix (h.eq (.prod d A i))
    · exact congrArg ix (h.eq (.prod d B i))
  · intro o i
    exact congrArg ix (h.eq (.dup (o,false) a i))
  · rintro ⟨d,j⟩ i
    cases j
    · exact congrArg ix (h.eq (.dup ((d,false),true) a i))
    · exact congrArg ix (h.eq (.dup ((d,true),true) a i))

theorem Diagram.solve {m : Motion E} (h : Diagram n m) :
    Solves n (act m) := by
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
  · intro p
    cases p with
    | prod d t i => cases t <;> simp [headH, headJ, act, h.edgeSquare d i]
    | dup k t i => cases t <;> simp [headH, headJ, act, h.copySquare k i]

namespace Diagram
variable {m : Motion E} (h : Diagram n m)
include h

theorem copyInv (k : Copy E) : Square (m.copy k) := by
  rw [inverse_eq (h.copySquare k) (h.copyTest k)]
  exact h.copySquare k

theorem second (o : Occ E) : m.role o = m.copy (o,true) :=
  inverse_eq (h.copyInv _) (h.entering o)

theorem first (o : Occ E) : Profile.D ∘ m.role o = m.copy (o,false) := by
  funext i
  have e := h.between o (m.copy (o,false) i)
  rw [h.copyInv _ _] at e
  rw [Function.comp_apply, h.second, e, half_twice]

theorem roleInv (o : Occ E) : Square (m.role o) := by
  rw [h.second]
  exact h.copyInv _

theorem propagate (o : Occ E) : m.role (n o) = m.role o := by
  have e := Profile.forced _ _ _ _ (h.copyInv (n o,false)) (h.copyInv (n o,true))
    (h.leaving o) (h.between (n o)) (h.entering (n o))
  exact e.2.1.trans e.1.symm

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

theorem Diagram.valueAt {ρ : Rotation g} {m : Motion E}
    (h : Diagram ρ.next m) (o : Occ E) : value g m (vertex g o) = m.role o := by
  have ex : ∃ j, vertex g j = vertex g o := ⟨o,rfl⟩
  rw [value, dite_eq_left ex]
  exact h.agree _ o (ρ.cycle _ _ (Classical.choose_spec ex))

#print axioms Solves.forced
#print axioms equations
#print axioms Diagram.solve
#print axioms Diagram.valueAt

end Count.Profile.Core
