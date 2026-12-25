import Completion
import FourPositions

/-!
Sections 170-175 of alternative-reduction.md. Explicit tables on labelled slots.
The edge type E indexes edges, each with two endpoints. A directed edge
chooses their order. A position in the cyclic list of a vertex is an
occurrence, specifying both a directed edge and one of its two roles.
Each occurrence has two distinct preceding copies.

The equivalence below is uniform in the attachment permutation and in
every string length. Fullness of H and HJ is a separate question.
-/
namespace GraphSlots
open FourPositions Completion

abbrev Directed (E : Type) := E × Bool
abbrev Occ (E : Type) := Directed E × Bool
abbrev Copy (E : Type) := Occ E × Bool
abbrev Action := Point → Point

variable {V E : Type}

def vertex (g : E → Bool → V) (o : Occ E) : V :=
  g o.1.1 (o.1.2 ^^ o.2)

def Colourable (g : E → Bool → V) : Prop :=
  ∃ c : V → Colour, ∀ e, c (g e false) ≠ c (g e true)

/-- A cyclic listing at each incident vertex. Isolated vertices need no list. -/
structure Rotation (g : E → Bool → V) where
  next : Occ E → Occ E
  prev : Occ E → Occ E
  left : ∀ o, prev (next o) = o
  right : ∀ o, next (prev o) = o
  same : ∀ o, vertex g (next o) = vertex g o
  cycle : ∀ o o', vertex g o = vertex g o' → Reach next o o'

theorem Rotation.inj {g : E → Bool → V} (r : Rotation g) :
    Function.Injective r.next :=
  fun {o o'} h => (r.left o).symm.trans ((congrArg r.prev h).trans (r.left o'))

/-- The two free exits of each product and each copy, plus the spare pair.
A second copy of this type indexes the free entrances. -/
inductive Port (E : Type) where
  | prod (d : Directed E) (side : Bool) (i : Point)
  | dup (k : Copy E) (side : Bool) (i : Point)
  | spare (b : Bool)
  deriving DecidableEq

inductive Slot where
  | a | b | c
  deriving DecidableEq
open Slot

inductive Site (short : Port E → Bool) where
  | prod (d : Directed E) (slot : Point) (i : Point)
  | dup (k : Copy E) (slot : Slot) (i : Point)
  | es (d : Directed E) (i : Point)
  | cs (k : Copy E) (i : Point)
  | spare (b : Bool)
  | first (p : Port E)
  | middle (p : Port E) (h : short p = false)
  | last (p : Port E)
  deriving DecidableEq

inductive Part (E : Type) where
  | prod (d : Directed E)
  | dup (k : Copy E)
  | es (d : Directed E)
  | cs (k : Copy E)
  | spare
  | first (p : Port E)
  | middle (p : Port E)
  | last (p : Port E)
  deriving DecidableEq

variable {s : Port E → Bool}
open Point

def part : Site s → Part E
  | .prod d _ _ => .prod d
  | .dup k _ _ => .dup k
  | .es d _ => .es d
  | .cs k _ => .cs k
  | .spare _ => .spare
  | .first p => .first p
  | .middle p _ => .middle p
  | .last p => .last p

def back : Action
  | A => D
  | B => A
  | C => B
  | D => C

@[simp] theorem z_back (i : Point) : z (back i) = i := by cases i <;> rfl
@[simp] theorem back_z (i : Point) : back (z i) = i := by cases i <;> rfl

-- The two ends d, α(d) and the two starts i, β(i) of Sections 174-175.
def tailH : Port E → Site s
  | .prod d false i => .prod d A i
  | .prod d true i => .prod d D i
  | .dup k false i => .dup k a i
  | .dup k true i => .dup k c i
  | .spare u => .spare u

def tailJ : Port E → Site s
  | .prod d false i => .prod d D i
  | .prod d true i => .prod d C i
  | .dup k false i => .dup k c i
  | .dup k true i => .dup k b i
  | .spare u => .spare (!u)

def headH : Port E → Site s
  | .prod d false i => .prod d C i
  | .prod d true i => .es d i
  | .dup k false i => .dup k b i
  | .dup k true i => .cs k i
  | .spare u => .spare u

def headJ : Port E → Site s
  | .prod d false i => .prod d A i
  | .prod d true i => .es d i
  | .dup k false i => .dup k a i
  | .dup k true i => .cs k i
  | .spare u => .spare u

def second (s : Port E → Bool) (p : Port E) : Site s :=
  if h : s p = false then .middle p h else .last p

variable (n : Occ E → Occ E) (w : Port E → Port E)

def intoH (k : Copy E) (i : Point) : Site s :=
  if k.2 then .prod k.1.1 (if k.1.2 then B else D) i else .dup (k.1,true) a i

def intoJ (k : Copy E) (i : Point) : Site s :=
  if k.2 then .prod k.1.1 (if k.1.2 then D else B) i else .dup (k.1,true) c i

/-- The H-table. The second copy sends its variable to one of the
two remaining square slots of a product. -/
def H : Site s → Site s
  | .prod d A i => .first (.prod d false i)
  | .prod d B i => .dup (n (d,false),false) a i
  | .prod d C i => .dup (n (d,true),false) a i
  | .prod d D i => .first (.prod d true i)
  | .dup k a i => .first (.dup k false i)
  | .dup k b i => intoH k i
  | .dup k c i => .first (.dup k true i)
  | .es d i => .prod d A i
  | .cs k i => .dup k c i
  | .spare u => .first (.spare u)
  | .first p => second s p
  | .middle p _ => .last p
  | .last p => headH (w p)

/-- The J-table uses the same strings. Only the edge sources have a twist. -/
def J : Site s → Site s
  | .prod d A i => .dup (n (d,false),false) c i
  | .prod d B i => .dup (n (d,true),false) c i
  | .prod d C i => .first (.prod d true i)
  | .prod d D i => .first (.prod d false i)
  | .dup k a i => intoJ k i
  | .dup k b i => .first (.dup k true i)
  | .dup k c i => .first (.dup k false i)
  | .es d i => .prod d C (back i)
  | .cs k i => .dup k b i
  | .spare u => .first (.spare (!u))
  | .first p => second s p
  | .middle p _ => .last p
  | .last p => headJ (w p)

theorem H_tail (p : Port E) : H n w (tailH p : Site s) = .first p := by
  cases p with
  | prod d t i | dup d t i => cases t <;> rfl
  | spare b => rfl

theorem J_tail (p : Port E) : J n w (tailJ p : Site s) = .first p := by
  cases p with
  | prod d t i | dup d t i => cases t <;> rfl
  | spare b => cases b <;> rfl

def beforeLast (s : Port E → Bool) (p : Port E) : Site s :=
  if h : s p = false then .middle p h else .first p

-- In the inverse tables n and w stand for the inverse permutations.
def revH : Site s → Site s
  | .prod d A i => .es d i
  | .prod d B i => .dup ((d,true),true) b i
  | .prod d C i => .last (w (.prod d false i))
  | .prod d D i => .dup ((d,false),true) b i
  | .dup k a i =>
    if k.2 then .dup (k.1,false) b i else .prod (n k.1).1 (if (n k.1).2 then C else B) i
  | .dup k b i => .last (w (.dup k false i))
  | .dup k c i => .cs k i
  | .es d i => .last (w (.prod d true i))
  | .cs k i => .last (w (.dup k true i))
  | .spare u => .last (w (.spare u))
  | .first p => tailH p
  | .middle p _ => .first p
  | .last p => beforeLast s p

def revJ : Site s → Site s
  | .prod d A i => .last (w (.prod d false i))
  | .prod d B i => .dup ((d,false),true) a i
  | .prod d C i => .es d (z i)
  | .prod d D i => .dup ((d,true),true) a i
  | .dup k a i => .last (w (.dup k false i))
  | .dup k b i => .cs k i
  | .dup k c i =>
    if k.2 then .dup (k.1,false) a i else .prod (n k.1).1 (if (n k.1).2 then B else A) i
  | .es d i => .last (w (.prod d true i))
  | .cs k i => .last (w (.dup k true i))
  | .spare u => .last (w (.spare u))
  | .first p => tailJ p
  | .middle p _ => .first p
  | .last p => beforeLast s p

theorem revH_head (p : Port E) : revH n w (headH p : Site s) = .last (w p) := by
  cases p with
  | prod d t i | dup d t i => cases t <;> rfl
  | spare u => rfl

theorem revJ_head (p : Port E) : revJ n w (headJ p : Site s) = .last (w p) := by
  cases p with
  | prod d t i | dup d t i => cases t <;> rfl
  | spare u => rfl

variable {n w} {r : Occ E → Occ E} {v : Port E → Port E}

theorem leftH (ln : ∀ o, r (n o) = o) (lw : ∀ p, v (w p) = p) (x : Site s) :
    revH r v (H n w x) = x := by
  cases x with
  | prod d t i => cases t <;> simp [H, revH, tailH, ln]
  | dup k t i =>
    obtain ⟨⟨d,u⟩,b'⟩ := k
    cases t <;> cases b' <;> cases u <;> rfl
  | first p => cases h : s p <;> simp [H, second, revH, beforeLast, h]
  | middle p h => simp [H, revH, beforeLast, h]
  | last p => rw [H, revH_head, lw]
  | _ => rfl

theorem leftJ (ln : ∀ o, r (n o) = o) (lw : ∀ p, v (w p) = p) (x : Site s) :
    revJ r v (J n w x) = x := by
  cases x with
  | prod d t i => cases t <;> simp [J, revJ, tailJ, ln]
  | dup k t i =>
    obtain ⟨⟨d,u⟩,b'⟩ := k
    cases t <;> cases b' <;> cases u <;> rfl
  | es d i => simp [J, revJ]
  | spare u => cases u <;> rfl
  | first p => cases h : s p <;> simp [J, second, revJ, beforeLast, h]
  | middle p h => simp [J, revJ, beforeLast, h]
  | last p => rw [J, revJ_head, lw]
  | _ => rfl

theorem rightH (rn : ∀ o, n (r o) = o) (rw' : ∀ p, w (v p) = p) (x : Site s) :
    H n w (revH r v x) = x := by
  cases x with
  | prod d t i => cases t <;> simp [H, revH, intoH, rw', headH]
  | dup k t i =>
    obtain ⟨o,u⟩ := k
    cases t <;> cases u <;> simp [H, revH, intoH, rw', headH]
    cases h : r o with
    | mk d j =>
      have e := rn o
      rw [h] at e
      cases j <;> simp [e]
  | first p => rw [revH, H_tail]
  | middle p h => simp [H, revH, second, h]
  | last p => cases h : s p <;> simp [H, revH, beforeLast, second, h]
  | _ => simp [H, revH, rw', headH]

theorem rightJ (rn : ∀ o, n (r o) = o) (rw' : ∀ p, w (v p) = p) (x : Site s) :
    J n w (revJ r v x) = x := by
  cases x with
  | prod d t i => cases t <;> simp [J, revJ, intoJ, rw', headJ]
  | dup k t i =>
    obtain ⟨o,u⟩ := k
    cases t <;> cases u <;> simp [J, revJ, intoJ, rw', headJ]
    cases h : r o with
    | mk d j =>
      have e := rn o
      rw [h] at e
      cases j <;> simp [e]
  | first p => rw [revJ, J_tail]
  | middle p h => simp [J, revJ, second, h]
  | last p => cases h : s p <;> simp [J, revJ, beforeLast, second, h]
  | _ => simp [J, revJ, rw', headJ]

theorem fromInverse {α : Type} {f g : α → α}
    (l : ∀ x, g (f x) = x) (r' : ∀ x, f (g x) = x) : Bijective f :=
  ⟨fun {x y} e => (l x).symm.trans ((congrArg g e).trans (l y)), fun y => ⟨g y, r' y⟩⟩

theorem tables {g : E → Bool → V} (ρ : Rotation g) (hw : Bijective w) (s : Port E → Bool) :
    Bijective (H (s := s) ρ.next w) ∧ Bijective (J (s := s) ρ.next w) := by
  let v p := Classical.choose (hw.2 p)
  have wv (p : Port E) : w (v p) = p := Classical.choose_spec (hw.2 p)
  have vw (p : Port E) : v (w p) = p := hw.1 (wv (w p))
  exact ⟨fromInverse (leftH ρ.left vw) (rightH ρ.right wv),
    fromInverse (leftJ ρ.left vw) (rightJ ρ.right wv)⟩

#print axioms tables

end GraphSlots
