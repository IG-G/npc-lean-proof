import ProfileAudit

/-! Any finite sequence of natural coefficients is a histogram of
consistent assignments. The construction is unary in the coefficients.
This is an existence result, independent of uniform complexity bounds. -/
namespace Count.Profile
open TreeTime CircuitSAT

namespace Unary

private def single : Lift.Cover Unit := ⟨[()],by simp,by intro i; simp⟩

private theorem empty {A : Type} (h : A → False) : Size A 0 :=
  ⟨⟨[],by simp,fun x => (h x).elim⟩,rfl⟩

private theorem sum_size {A B : Type} {a b : Nat} (h : Size A a) (k : Size B b) :
    Size (A ⊕ B) (a+b) := by
  obtain ⟨l,rfl⟩ := h
  obtain ⟨r,rfl⟩ := k
  exact ⟨_,GraphSAT.combine_length l r⟩

/-- Setting the control wire to false will leave just one assignment,
of score zero. Setting it to true will select the desired histogram. -/
structure Stage where
  net : Net
  root : net.V
  marks : List net.V

abbrev Entry (t : Stage) (b : Bool) (j : Nat) :=
  {u : t.net.V → Bool // t.net.network.Holds u ∧ u t.root = b ∧ ones t.net t.marks u = j}

def unitMass (j : Nat) := if j = 0 then 1 else 0

def Has (p : Nat → Nat) :=
  ∃ t : Stage, ∀ b j, Size (Entry t b j) (if b then p j else unitMass j)

private def start : Stage :=
  ⟨⟨Unit, Unit, single, single, Key.unit, Key.unit, ⟨fun _ => .pin () false⟩⟩, (), []⟩

private theorem base : Has (fun _ => 0) := by
  refine ⟨start,?_⟩
  have fixed (b : Bool) (j : Nat) (u : Entry start b j) : b = false ∧ j = 0 :=
    ⟨u.property.2.1.symm.trans (u.property.1 ()),u.property.2.2.symm⟩
  intro b j
  cases b
  · cases j with
    | zero =>
      let y : Entry start false 0 := ⟨fun _ => false, fun _ => rfl, rfl, rfl⟩
      exact ⟨⟨[y],by simp,fun x => List.mem_singleton.mpr (Subtype.ext
        (funext fun i => by cases i; exact x.property.1 ()))⟩,rfl⟩
    | succ j => exact empty fun u => Nat.succ_ne_zero _ (fixed _ _ u).2
  · exact empty fun u => Bool.noConfusion (fixed _ _ u).1

private def move {A : Type} : Gate A → Gate (A ⊕ Bool)
  | .pin x b => .pin (.inl x) b
  | .nand x y z => .nand (.inl x) (.inl y) (.inl z)

private theorem move_iff {A : Type} (g : Gate A) (v : A ⊕ Bool → Bool) :
    (move g).Holds v ↔ g.Holds (v ∘ Sum.inl) := by
  cases g <;> rfl

variable (t : Stage)

/-- Two NAND gates with a shared output impose old root ⇒ new root.
That output is uniquely the complement of the old root. -/
private def add : Stage where
  net := {
    V := t.net.V ⊕ Bool
    G := t.net.G ⊕ Bool
    wires := GraphSAT.combine t.net.wires GraphSlots.bits
    gates := GraphSAT.combine t.net.gates GraphSlots.bits
    wkey := t.net.wkey.sum Key.bits
    gkey := t.net.gkey.sum Key.bits
    network := ⟨fun
      | .inl g => move (t.net.network.gate g)
      | .inr false => .nand (.inl t.root) (.inl t.root) (.inr true)
      | .inr true => .nand (.inl t.root) (.inr false) (.inr true)⟩ }
  root := .inr false
  marks := t.marks.map Sum.inl

private theorem unchanged (v : t.net.V ⊕ Bool → Bool) :
    ones (add t).net (add t).marks v = ones t.net t.marks (v ∘ Sum.inl) := by
  change ((t.marks.map Sum.inl).filter v).length = (t.marks.filter (v ∘ Sum.inl)).length
  generalize t.marks = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : v (.inl i) <;> simp [h,ih]

private abbrev Previous (b : Bool) (j : Nat) :=
  {u : t.net.V → Bool // t.net.network.Holds u ∧
    (if b then True else u t.root = false) ∧ ones t.net t.marks u = j}

private def extend (b : Bool) (u : t.net.V → Bool) : t.net.V ⊕ Bool → Bool
  | .inl v => u v
  | .inr false => b
  | .inr true => !(u t.root)

private theorem add_iff (v : t.net.V ⊕ Bool → Bool) :
    (add t).net.network.Holds v ↔ t.net.network.Holds (v ∘ Sum.inl) ∧
      (if v (.inr false) then True else v (.inl t.root) = false) ∧
      v (.inr true) = !(v (.inl t.root)) := by
  have logic (x y z : Bool) : (z = !(x && x) ∧ z = !(x && y)) ↔
      (if y then True else x = false) ∧ z = !x := by
    cases x <;> cases y <;> cases z <;> decide
  constructor
  · intro h
    exact ⟨fun g => (move_iff _ _).mp (h (.inl g)),
      (logic _ _ _).mp ⟨h (.inr false),h (.inr true)⟩⟩
  · rintro ⟨old,rest⟩ (g | b)
    · exact (move_iff _ _).mpr (old g)
    · have h := (logic _ _ _).mpr rest
      cases b
      · exact h.1
      · exact h.2

private def addIso (b : Bool) (j : Nat) : Iso (Previous t b j) (Entry (add t) b j) where
  toFun x := ⟨extend t b x.val,
    (add_iff t _).mpr ⟨x.property.1,x.property.2.1,rfl⟩,rfl,
    (unchanged t _).trans x.property.2.2⟩
  invFun x := by
    have h := (add_iff t _).mp x.property.1
    have root : x.val (.inr false) = b := x.property.2.1
    rw [root] at h
    exact ⟨x.val ∘ Sum.inl,h.1,h.2.1,(unchanged t _).symm.trans x.property.2.2⟩
  left _ := rfl
  right x := by
    apply Subtype.ext
    funext a
    change extend t b (x.val ∘ Sum.inl) a = x.val a
    rcases a with v | b
    · rfl
    cases b
    · exact x.property.2.1.symm
    · exact ((add_iff t _).mp x.property.1).2.2.symm

private def branch (j : Nat) :
    Iso (Entry t true j ⊕ Entry t false j) (Previous t true j) where
  toFun
    | .inl y => ⟨y.val,y.property.1,trivial,y.property.2.2⟩
    | .inr y => ⟨y.val,y.property.1,trivial,y.property.2.2⟩
  invFun x := if h : x.val t.root = true then .inl ⟨x.val,x.property.1,h,x.property.2.2⟩
    else .inr ⟨x.val,x.property.1,Bool.eq_false_iff.mpr h,x.property.2.2⟩
  left := by
    rintro (x | x) <;> simp [x.property.2.1]
  right x := by by_cases h : x.val t.root = true <;> simp [h] <;> rfl

variable {p : Nat → Nat}

private theorem plus_one (h : Has p) : Has (fun j => p j + unitMass j) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨add u,?_⟩
  intro b j
  cases b
  · exact (hu false j).congr (addIso u false j)
  · exact (sum_size (hu true j) (hu false j)).congr ((branch u j).trans (addIso u true j))

private theorem plus (h : Has p) (n : Nat) :
    Has (fun j => if j = 0 then p j + n else p j) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have e : (fun j => if j = 0 then p j + (n+1) else p j) =
        (fun j => (if j = 0 then p j + n else p j) + unitMass j) := by
      funext j
      by_cases hj : j = 0 <;> simp [unitMass,hj,Nat.add_assoc]
    rw [e]
    exact plus_one ih

private def shift : Stage := { t with marks := t.root :: t.marks }

private def up (q : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => q j

private theorem raised (h : Has p) : Has (up p) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨shift u,?_⟩
  intro b j
  cases b
  · have eq : Entry (shift u) false j = Entry u false j := by
      unfold Entry shift
      apply congrArg Subtype
      funext y
      cases e : y u.root <;> simp [ones,e]
    rw [eq]
    exact hu false j
  · cases j with
    | zero =>
      apply empty
      intro y
      let v : u.net.V → Bool := y.val
      have root : v u.root = true := y.property.2.1
      have bad : ones u.net (u.root :: u.marks) v = 0 := y.property.2.2
      simp [ones,root] at bad
    | succ j =>
      have eq : Entry (shift u) true (j+1) = Entry u true j := by
        unfold Entry shift
        apply congrArg Subtype
        funext y
        cases e : y u.root <;> simp [ones,e]
      rw [eq]
      exact hu true j

/-- First raise all scores by one, then add a separate assignment of
score zero for each unit in the next coefficient. -/
theorem stages (Q : List Nat) : Has (fun j => (Q[j]?).getD 0) := by
  induction Q with
  | nil =>
    simp only [List.getElem?_nil,Option.getD_none]
    exact base
  | cons n Q ih =>
    have e : (fun j => ((n::Q)[j]?).getD 0) =
        (fun j => if j = 0 then up (fun i => (Q[i]?).getD 0) j + n
          else up (fun i => (Q[i]?).getD 0) j) := by
      funext j
      cases j <;> simp [up]
    rw [e]
    exact plus (raised ih) n

def finish : Net where
  V := t.net.V
  G := t.net.G ⊕ Unit
  wires := t.net.wires
  gates := GraphSAT.combine t.net.gates single
  wkey := t.net.wkey
  gkey := t.net.gkey.sum Key.unit
  network := ⟨fun
    | .inl g => t.net.network.gate g
    | .inr _ => .pin t.root true⟩

def finishIso (j : Nat) :
    Iso (Entry t true j)
      {y : Labellings (finish t) // ones (finish t) t.marks y.val = j} where
  toFun x := ⟨⟨x.val,by
    rintro (g | _)
    · exact x.property.1 g
    · exact x.property.2.1⟩,x.property.2.2⟩
  invFun y := ⟨y.val.val,fun g => y.val.property (.inl g),y.val.property (.inr ()),y.property⟩
  left _ := rfl
  right _ := rfl

end Unary

/-- Coefficients are listed in increasing degree. Empty lists, internal
zeros and trailing zeros are allowed. The list of marks may repeat wires. -/
theorem polynomials (Q : List Nat) :
    ∃ (a : Net) (L : List a.V), ∀ j,
      card {y : Labellings a // ones a L y.val = j} = (Q[j]?).getD 0 := by
  obtain ⟨t,h⟩ := Unary.stages Q
  exact ⟨Unary.finish t,t.marks,fun j => ((h true j).congr (Unary.finishIso t j)).eq⟩

#print axioms Unary.stages
#print axioms polynomials
end Count.Profile
