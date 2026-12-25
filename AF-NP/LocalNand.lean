import NPTime
import CoverTime

/-! Any fixed Boolean predicate on finitely many bits can be used as a
local test. The internal wires of separate copies will be disjoint.
The possibly large truth table depends only on the fixed predicate. -/

namespace TreeTime
open CircuitSAT
variable {A B C : Type}

def relocate (k : B → C) : Gate B → Gate C
  | .nand x y z => .nand (k x) (k y) (k z)
  | .pin x b => .pin (k x) b

theorem relocate_iff (k : B → C) (g : Gate B) (v : C → Bool) :
    (relocate k g).Holds v ↔ g.Holds (v ∘ k) := by
  cases g <;> rfl

/-- External wires A and one internal wire for each constraint. -/
structure Block (A : Type) where
  I : Type
  ids : Lift.Cover I
  key : Key I
  gate : I → Gate (A ⊕ I)
  out : A ⊕ I

namespace Block
variable (p q : Block A)

def read (s : A → Bool) (t : B → Bool) : A ⊕ B → Bool
  | .inl a => s a
  | .inr i => t i

def Produces (s : A → Bool) (b : Bool) :=
  ∃ t : p.I → Bool, (∀ i, (p.gate i).Holds (read s t)) ∧ read s t p.out = b

def input (i : A) : Block A where
  I := Unit
  ids := Circuit.outputRow
  key := Key.unit
  gate _ := .pin (.inr ()) false
  out := .inl i

def fixed (b : Bool) : Block A where
  I := Unit
  ids := Circuit.outputRow
  key := Key.unit
  gate _ := .pin (.inr ()) b
  out := .inr ()

abbrev PairId := Unit ⊕ p.I ⊕ q.I

def lh : A ⊕ p.I → A ⊕ PairId p q
  | .inl i => .inl i
  | .inr i => .inr (.inr (.inl i))

def rh : A ⊕ q.I → A ⊕ PairId p q
  | .inl i => .inl i
  | .inr i => .inr (.inr (.inr i))

def both : Block A where
  I := PairId p q
  ids := GraphSAT.combine Circuit.outputRow (GraphSAT.combine p.ids q.ids)
  key := Key.unit.sum (p.key.sum q.key)
  gate
    | .inl _ => .nand (lh p q p.out) (rh p q q.out) (.inr (.inl ()))
    | .inr (.inl i) => relocate (lh p q) (p.gate i)
    | .inr (.inr i) => relocate (rh p q) (q.gate i)
  out := .inr (.inl ())

theorem left_read (s : A → Bool) (t : PairId p q → Bool) :
    read s t ∘ lh p q = read s (fun i => t (.inr (.inl i))) := by
  funext i; cases i <;> rfl

theorem right_read (s : A → Bool) (t : PairId p q → Bool) :
    read s t ∘ rh p q = read s (fun i => t (.inr (.inr i))) := by
  funext i; cases i <;> rfl

theorem both_iff (s : A → Bool) (b : Bool) :
    (both p q).Produces s b ↔
      ∃ x y, p.Produces s x ∧ q.Produces s y ∧ b = !(x && y) := by
  constructor
  · rintro ⟨t,h,v⟩
    refine ⟨read s t (lh p q p.out),read s t (rh p q q.out),⟨fun i => t (.inr (.inl i)),?_,?_⟩,
      ⟨fun i => t (.inr (.inr i)),?_,?_⟩,v.symm.trans (h (.inl ()))⟩
    · rw [← left_read p q s t]
      exact fun i => (relocate_iff _ _ _).mp (h (.inr (.inl i)))
    · rw [← left_read p q s t]; rfl
    · rw [← right_read p q s t]
      exact fun i => (relocate_iff _ _ _).mp (h (.inr (.inr i)))
    · rw [← right_read p q s t]; rfl
  · rintro ⟨x,y,⟨u,hu,ux⟩,⟨v,hv,vy⟩,rfl⟩
    let t : PairId p q → Bool
      | .inl _ => !(x && y)
      | .inr (.inl i) => u i
      | .inr (.inr i) => v i
    refine ⟨t,?_,rfl⟩
    rintro (a | i | i)
    · change (!(x && y)) = !((read s t ∘ lh p q) p.out && (read s t ∘ rh p q) q.out)
      rw [left_read,right_read]
      change (!(x && y)) = !(read s u p.out && read s v q.out)
      rw [ux,vy]
    · apply (relocate_iff (lh p q) (p.gate i) (read s t)).mpr
      rw [left_read]; exact hu i
    · apply (relocate_iff (rh p q) (q.gate i) (read s t)).mpr
      rw [right_read]; exact hv i

end Block

def HasBlock (f : (A → Bool) → Bool) :=
  ∃ p : Block A, ∀ s b, p.Produces s b ↔ b = f s

namespace HasBlock
variable {f g : (A → Bool) → Bool}

theorem input (i : A) : HasBlock (fun s => s i) := by
  refine ⟨Block.input i, fun s b => ?_⟩
  exact ⟨fun ⟨_,_,h⟩ => h.symm,fun h => ⟨fun _ => false,fun _ => rfl,h.symm⟩⟩

theorem fixed (b : Bool) : HasBlock (fun _ : A → Bool => b) := by
  refine ⟨Block.fixed b, fun s a => ?_⟩
  exact ⟨fun ⟨_,h,k⟩ => k.symm.trans (h ()),fun h => ⟨fun _ => b,fun _ => rfl,h.symm⟩⟩

theorem nand (h : HasBlock f) (k : HasBlock g) :
    HasBlock (fun s => !(f s && g s)) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p.both q,fun s b => by simp [Block.both_iff,hp,hq]⟩

theorem branch (i : A) (h : HasBlock f) (k : HasBlock g) :
    HasBlock (fun s => if s i then f s else g s) := by
  have v := input i
  have eq : (fun s => if s i then f s else g s) =
      fun s => !(!(s i && f s) && !(!(s i && s i) && g s)) := by
    funext s
    cases s i <;> cases f s <;> cases g s <;> rfl
  rw [eq]
  exact (v.nand h).nand ((v.nand v).nand k)

private theorem synth (l : List A) (f : (A → Bool) → Bool)
    (agree : ∀ s t, (∀ i ∈ l, s i = t i) → f s = f t) : HasBlock f := by
  classical
  induction l generalizing f with
  | nil =>
    have eq : f = (fun _ => f (fun _ => false)) :=
      funext fun s => agree _ _ (by simp)
    rw [eq]; exact fixed _
  | cons i l ih =>
    let g (b : Bool) (s : A → Bool) := f (fun j => if i = j then b else s j)
    have build (b : Bool) : HasBlock (g b) := by
      apply ih
      intro s t same
      apply agree
      intro j hj
      rcases List.mem_cons.mp hj with rfl | mem
      · simp
      · simp [same j mem]
    have eq : f = (fun s => if s i then g true s else g false s) := by
      funext s
      have self : (fun j => if i = j then s i else s j) = s := by
        funext j; split <;> simp_all
      have hx : f s = g (s i) s := congrArg f self.symm
      cases h : s i <;> simp [h] at hx <;> exact hx
    rw [eq]
    exact branch i (build true) (build false)

theorem finite (l : List A) (all : ∀ i, i ∈ l) (f : (A → Bool) → Bool) : HasBlock f :=
  synth l f (fun _ _ h => congrArg f (funext fun i => h i (all i)))

#print axioms finite
end HasBlock
end TreeTime
