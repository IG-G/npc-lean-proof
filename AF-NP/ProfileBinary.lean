import ProfilePolynomials

/-! Dense binary coefficients. Process the list from its high end.
The first mark records whether the current score is positive. Two
operations on the zero-score assignments suffice for every digit.
The number of marks equals the number of coefficients. -/
namespace Count.Profile
open TreeTime CircuitSAT Unary
open GraphSAT (Pos)

/-- Ordinary binary lengths, using one digit for a zero coefficient. -/
def binaryLength (Q : List Nat) := (Q.map (fun q => q.log2 + 1)).sum

namespace Digits

private theorem empty {A : Type} (h : A → False) : Size A 0 :=
  ⟨⟨[],by simp,fun x => (h x).elim⟩,rfl⟩

private theorem sum_size {A B : Type} {a b : Nat} (h : Size A a) (k : Size B b) :
    Size (A ⊕ B) (a+b) := by
  obtain ⟨l,rfl⟩ := h
  obtain ⟨r,rfl⟩ := k
  exact ⟨_,GraphSAT.combine_length l r⟩

private def partition {A : Type} (f : A → Bool) :
    Iso ({x // f x = false} ⊕ {x // f x = true}) A where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if h : f x = true then .inr ⟨x,h⟩ else .inl ⟨x,Bool.eq_false_iff.mpr h⟩
  left := by rintro (⟨x,h⟩ | ⟨x,h⟩) <;> simp [h]
  right := by intro x; split <;> rfl

structure State where
  s : Stage
  positive : s.net.V

structure Good (t : State) (p : Nat → Nat) : Prop where
  count : ∀ b j, Size (Entry t.s b j) (if b then p j else unitMass j)
  detect : ∀ b j (x : Entry t.s b j), x.val t.positive = false ↔ j = 0

def Bound (t : State) (d k : Nat) : Prop :=
  t.s.net.wires.xs.length ≤ 1 + 6*d ∧ t.s.net.gates.xs.length ≤ 1 + 8*d ∧
  t.s.marks.length = k

private def single : Lift.Cover Unit := ⟨[()],by simp,by intro i; simp⟩

private def start : State :=
  ⟨⟨⟨Unit, Unit, single, single, Key.unit, Key.unit, ⟨fun _ => .pin () false⟩⟩, (), []⟩, ()⟩

private theorem base : Good start (fun _ => 0) := by
  have fixed (b : Bool) (j : Nat) (u : Entry start.s b j) : b = false ∧ j = 0 :=
    ⟨u.property.2.1.symm.trans (u.property.1 ()),u.property.2.2.symm⟩
  refine ⟨?_,fun b j u => ⟨fun _ => (fixed b j u).2,fun _ => u.property.1 ()⟩⟩
  intro b j
  cases b
  · cases j with
    | zero =>
      let y : Entry start.s false 0 := ⟨fun _ => false, fun _ => rfl, rfl, rfl⟩
      exact ⟨⟨[y],by simp,fun x => List.mem_singleton.mpr (Subtype.ext
        (funext fun i => by cases i; exact x.property.1 ()))⟩,rfl⟩
    | succ j => exact empty fun u => Nat.succ_ne_zero _ (fixed _ _ u).2
  · exact empty fun u => Bool.noConfusion (fixed _ _ u).1

private def move {A : Type} : Gate A → Gate (A ⊕ Pos)
  | .pin x b => .pin (.inl x) b
  | .nand x y z => .nand (.inl x) (.inl y) (.inl z)

private theorem move_iff {A : Type} (g : Gate A) (v : A ⊕ Pos → Bool) :
    (move g).Holds v ↔ g.Holds (v ∘ Sum.inl) := by
  cases g <;> rfl

variable (t : State) (dbl : Bool)

private abbrev W := t.s.net.V ⊕ Pos

private def root : W t := if dbl then .inl t.s.root else .inr .left
private def choice : W t := if dbl then .inr .left else .inl t.s.root

/-- A choice implies the root. When doubling, it also requires score
zero. When adding, the choice is the previous root, so disabling it
gives the single new assignment. -/
private def step : State where
  s := {
    net := {
      V := W t
      G := t.s.net.G ⊕ FourPositions.Point
      wires := GraphSAT.combine t.s.net.wires GraphSAT.positions
      gates := GraphSAT.combine t.s.net.gates GraphSlots.points
      wkey := t.s.net.wkey.sum Key.pos
      gkey := t.s.net.gkey.sum Key.point
      network := ⟨fun
        | .inl g => move (t.s.net.network.gate g)
        | .inr .A => .nand (choice t dbl) (choice t dbl) (.inr .mid)
        | .inr .B => .nand (choice t dbl) (root t dbl) (.inr .mid)
        | .inr .C => if dbl then .nand (choice t dbl) (.inl t.positive) (.inr .right)
            else .pin (.inr .right) true
        | .inr .D => .pin (.inr .right) true⟩ }
    root := root t dbl
    marks := t.s.marks.map Sum.inl }
  positive := .inl t.positive

private def Allows (b c a : Bool) := c = true → b = true ∧ (dbl = true → a = false)

private theorem step_iff (v : W t → Bool) :
    (step t dbl).s.net.network.Holds v ↔ t.s.net.network.Holds (v ∘ Sum.inl) ∧
      Allows dbl (v (root t dbl)) (v (choice t dbl)) (v (.inl t.positive)) ∧
      v (.inr .mid) = !(v (choice t dbl)) ∧ v (.inr .right) = true := by
  have logic (b c a u w : Bool) :
      (u = !(c && c) ∧ u = !(c && b) ∧
       (if dbl then w = !(c && a) else w = true) ∧ w = true) ↔
      Allows dbl b c a ∧ u = !c ∧ w = true := by
    unfold Allows
    cases dbl <;> cases b <;> cases c <;> cases a <;> cases u <;> cases w <;> decide
  have third : ((step t dbl).s.net.network.gate (.inr .C)).Holds v ↔
      if dbl then v (.inr .right) = !(v (choice t dbl) && v (.inl t.positive))
      else v (.inr .right) = true := by cases dbl <;> rfl
  constructor
  · intro h
    exact ⟨fun g => (move_iff _ _).mp (h (.inl g)),
      (logic _ _ _ _ _).mp ⟨h (.inr .A),h (.inr .B),third.mp (h (.inr .C)),h (.inr .D)⟩⟩
  · rintro ⟨old,rest⟩ (g | i)
    · exact (move_iff _ _).mpr (old g)
    · have h := (logic _ _ _ _ _).mpr rest
      cases i
      · exact h.1
      · exact h.2.1
      · exact third.mpr h.2.2.1
      · exact h.2.2.2

private theorem unchanged (v : W t → Bool) :
    ones (step t dbl).s.net (step t dbl).s.marks v =
      ones t.s.net t.s.marks (v ∘ Sum.inl) := by
  change ((t.s.marks.map Sum.inl).filter v).length = (t.s.marks.filter (v ∘ Sum.inl)).length
  generalize t.s.marks = xs
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : v (.inl i) <;> simp [h,ih]

variable {b c : Bool} {j : Nat}

private def pick (x : Entry (step t dbl).s b j) := x.val (choice t dbl)
private abbrev Slice (b c : Bool) (j : Nat) :=
  {x : Entry (step t dbl).s b j // pick t dbl x = c}

private def old (b c : Bool) := if dbl then b else c

private def pull (y : Slice t dbl b c j) : Entry t.s (old dbl b c) j :=
  ⟨y.val.val ∘ Sum.inl, ((step_iff t dbl _).mp y.val.property.1).1, by
    cases dbl
    · exact y.property
    · exact y.val.property.2.1,
   (unchanged t dbl _).symm.trans y.val.property.2.2⟩

private def write (b c : Bool) (u : t.s.net.V → Bool) : W t → Bool
  | .inl v => u v
  | .inr .left => if dbl then c else b
  | .inr .mid => !c
  | .inr .right => true

private theorem root_write (x : Entry t.s (old dbl b c) j) :
    write t dbl b c x.val (root t dbl) = b := by
  cases dbl
  · rfl
  · exact x.property.2.1

private theorem choice_write (x : Entry t.s (old dbl b c) j) :
    write t dbl b c x.val (choice t dbl) = c := by
  cases dbl
  · exact x.property.2.1
  · rfl

private def Valid (b c : Bool) (j : Nat) :=
  c = true → b = true ∧ (dbl = true → j = 0)

variable {p : Nat → Nat} (h : Good t p)

include h in
private theorem valid (y : Slice t dbl b c j) : Valid dbl b c j := by
  have hr : y.val.val (root t dbl) = b := y.val.property.2.1
  have hc : y.val.val (choice t dbl) = c := y.property
  have a := ((step_iff t dbl _).mp y.val.property.1).2.1
  rw [hr,hc] at a
  intro hc'
  exact ⟨(a hc').1,fun hd => (h.detect _ _ (pull t dbl y)).mp ((a hc').2 hd)⟩

private def writeIso (good : Good t p) (ok : Valid dbl b c j) :
    Iso (Entry t.s (old dbl b c) j) (Slice t dbl b c j) where
  toFun x := ⟨⟨write t dbl b c x.val,by
    apply (step_iff t dbl _).mpr
    rw [root_write t dbl x,choice_write t dbl x]
    exact ⟨x.property.1,fun hc =>
      ⟨(ok hc).1,fun hd => (good.detect _ _ x).mpr ((ok hc).2 hd)⟩,rfl,rfl⟩,
    root_write t dbl x,(unchanged t dbl _).trans x.property.2.2⟩,choice_write t dbl x⟩
  invFun y := pull t dbl y
  left _ := rfl
  right y := by
    apply Subtype.ext
    apply Subtype.ext
    funext w
    change write t dbl b c (y.val.val ∘ Sum.inl) w = y.val.val w
    rcases w with i | i
    · rfl
    cases i
    · cases dbl
      · exact y.val.property.2.1.symm
      · exact y.property.symm
    · have u := ((step_iff t dbl _).mp y.val.property.1).2.2.1
      have hc : y.val.val (choice t dbl) = c := y.property
      rw [hc] at u
      exact u.symm
    · exact ((step_iff t dbl _).mp y.val.property.1).2.2.2.symm

private def digit (q : Nat → Nat) (i : Nat) :=
  if i = 0 then (if dbl then 2*q 0 else q 0 + 1) else q i

include h in
private theorem step_good : Good (step t dbl) (digit dbl p) := by
  constructor
  · intro b j
    have split {m n : Nat} (a : Size (Slice t dbl b false j) m)
        (d : Size (Slice t dbl b true j) n) :
        Size (Entry (step t dbl).s b j) (m+n) :=
      (sum_size a d).congr (partition (pick t dbl))
    have no (bad : ¬ Valid dbl b true j) : Size (Slice t dbl b true j) 0 :=
      empty fun y => bad (valid t dbl h y)
    have yes (ok : Valid dbl b true j) : Size (Slice t dbl b true j)
        (if old dbl b true then p j else unitMass j) :=
      (h.count _ _).congr (writeIso t dbl h ok)
    have first := (h.count _ _).congr (writeIso t dbl (b := b) (c := false)
      (j := j) h (by simp [Valid]))
    cases b
    · have e := split first (no (by simp [Valid]))
      simpa [old] using e
    · cases dbl
      · have e := split first (yes (by simp [Valid]))
        cases j <;> simpa [old,digit,unitMass,Nat.add_comm] using e
      · cases j
        · have e := split first (yes (by simp [Valid]))
          simpa [old,digit,Nat.two_mul] using e
        · have e := split first (no (by simp [Valid]))
          simpa [old,digit] using e
  · intro b j x
    exact h.detect _ _ (pull t dbl (c := pick t dbl x) ⟨x,rfl⟩)

private def raise : State := ⟨{ t.s with marks := t.s.root :: t.s.marks }, t.s.root⟩

private def up (q : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => q i

include h in
private theorem raise_good : Good (raise t) (up p) := by
  constructor
  · intro b j
    cases b
    · have eq : Entry (raise t).s false j = Entry t.s false j := by
        unfold Entry raise
        apply congrArg Subtype
        funext y
        cases e : y t.s.root <;> simp [ones,e]
      rw [eq]
      exact h.count false j
    · cases j with
      | zero =>
        apply empty
        intro y
        let v : t.s.net.V → Bool := y.val
        have hr : v t.s.root = true := y.property.2.1
        have bad : ones t.s.net (t.s.root :: t.s.marks) v = 0 := y.property.2.2
        simp [ones,hr] at bad
      | succ j =>
        have eq : Entry (raise t).s true (j+1) = Entry t.s true j := by
          unfold Entry raise
          apply congrArg Subtype
          funext y
          cases e : y t.s.root <;> simp [ones,e]
        rw [eq]
        exact h.count true j
  · intro b j y
    let v : t.s.net.V → Bool := y.val
    have hr : v t.s.root = b := y.property.2.1
    have marks : ones t.s.net (t.s.root :: t.s.marks) v = j := y.property.2.2
    change v t.s.root = false ↔ j = 0
    cases b
    · simp [ones,hr] at marks
      have off : Entry t.s false j := ⟨v,y.property.1,hr,marks⟩
      have zero : j = 0 := by
        by_cases e : j = 0
        · exact e
        obtain ⟨l,len⟩ := h.count false j
        simp [unitMass,e] at len
        have mem := l.all off
        simp [len] at mem
      simp [zero,hr]
    · simp [ones,hr] at marks
      simp [hr]
      omega

private def writeNat (n : Nat) : State :=
  if _ : n = 0 then t else
    let u := step (writeNat (n/2)) true
    if n%2 = 0 then u else step u false
termination_by n
decreasing_by omega

private def put (q : Nat → Nat) (n i : Nat) := if i = 0 then n else q i

include h in
private theorem writeNat_good (z : p 0 = 0) (n : Nat) : Good (writeNat t n) (put p n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [writeNat]
    by_cases zero : n = 0
    · have e : put p n = p := by
        funext i
        by_cases hi : i = 0 <;> simp [put,hi,z,zero]
      rw [dite_eq_left zero,e]
      exact h
    rw [dite_eq_right zero]
    have prev := ih (n/2) (by omega)
    have twice := step_good _ true prev
    by_cases even : n%2 = 0
    · have e : put p n = digit true (put p (n/2)) := by
        funext i
        by_cases hi : i = 0 <;> simp [digit,put,hi] <;> omega
      rw [e]
      simpa only [ite_eq_left even] using twice
    · have e : put p n = digit false (digit true (put p (n/2))) := by
        funext i
        by_cases hi : i = 0 <;> simp [digit,put,hi] <;> omega
      rw [e]
      simpa only [ite_eq_right even] using step_good _ false twice

private def length (n : Nat) := if n = 0 then 0 else n.log2 + 1

private theorem length_half {n : Nat} (h : n ≠ 0) : length n = length (n/2) + 1 := by
  by_cases big : 2 ≤ n
  · have half : n/2 ≠ 0 := by omega
    unfold length
    rw [ite_eq_right h,ite_eq_right half,Nat.log2_def n,ite_eq_left big]
  · have e : n = 1 := by omega
    subst n
    decide

private theorem costs :
    (step t dbl).s.net.wires.xs.length = t.s.net.wires.xs.length + 3 ∧
    (step t dbl).s.net.gates.xs.length = t.s.net.gates.xs.length + 4 ∧
    (step t dbl).s.marks.length = t.s.marks.length := by
  simp only [step,GraphSAT.combine_length,List.length_map]
  exact ⟨rfl,rfl,trivial⟩

private theorem writeNat_bound {d k : Nat} (hb : Bound t d k) (n : Nat) :
    Bound (writeNat t n) (d + length n) k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [writeNat]
    by_cases zero : n = 0
    · rw [dite_eq_left zero]
      simpa only [zero,length,↓reduceIte,Nat.add_zero] using hb
    rw [dite_eq_right zero,length_half zero]
    have prev := ih (n/2) (by omega)
    have twice := costs (writeNat t (n/2)) true
    have one := costs (step (writeNat t (n/2)) true) false
    unfold Bound at prev
    dsimp only
    split <;> unfold Bound <;> exact ⟨by omega,by omega,by omega⟩

/-- Start with the empty histogram. Each new mark raises all old
scores, so writing a binary coefficient at zero preserves them. -/
def build : List Nat → State
  | [] => start
  | n :: Q => writeNat (raise (build Q)) n

theorem build_good (Q : List Nat) : Good (build Q) (fun j => (Q[j]?).getD 0) := by
  induction Q with
  | nil =>
    simp only [List.getElem?_nil,Option.getD_none]
    exact base
  | cons n Q ih =>
    have e : (fun j => ((n::Q)[j]?).getD 0) =
        put (up (fun i => (Q[i]?).getD 0)) n := by
      funext j
      cases j <;> simp [up,put]
    rw [e,build]
    exact writeNat_good _ (raise_good _ ih) rfl n

theorem build_bound (Q : List Nat) : Bound (build Q) (binaryLength Q) Q.length := by
  induction Q with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,rfl⟩
  | cons n Q ih =>
    have more : Bound (raise (build Q)) (binaryLength Q) (Q.length+1) :=
      ⟨ih.1,ih.2.1,congrArg Nat.succ ih.2.2⟩
    have result := writeNat_bound _ more n
    have bits : length n ≤ n.log2+1 := by unfold length; split <;> omega
    rw [build,List.length_cons,show binaryLength (n::Q) = n.log2+1+binaryLength Q from rfl]
    unfold Bound at result ⊢
    exact ⟨by omega,by omega,result.2.2⟩

end Digits

def binaryNet (Q : List Nat) : Net := finish (Digits.build Q).s
def binaryMarks (Q : List Nat) : List (binaryNet Q).V := (Digits.build Q).s.marks

theorem binary_histogram (Q : List Nat) (j : Nat) :
    card {y : Labellings (binaryNet Q) //
      ones (binaryNet Q) (binaryMarks Q) y.val = j} = (Q[j]?).getD 0 :=
  (((Digits.build_good Q).count true j).congr (finishIso _ j)).eq

theorem binary_size (Q : List Nat) :
    (binaryNet Q).wires.xs.length ≤ 1 + 6*binaryLength Q ∧
    (binaryNet Q).gates.xs.length ≤ 2 + 8*binaryLength Q ∧
    (binaryMarks Q).length = Q.length := by
  have bound := Digits.build_bound Q
  refine ⟨bound.1,?_,bound.2.2⟩
  have eq : (binaryNet Q).gates.xs.length = (Digits.build Q).s.net.gates.xs.length + 1 := by
    unfold binaryNet finish
    rw [GraphSAT.combine_length]
    rfl
  have gates := bound.2.1
  omega

/-- Linear size in the total binary length of the dense list.
The theorem bounds wire and gate counts, without a running-time claim. -/
theorem binary_polynomials (Q : List Nat) :
    ∃ (a : Net) (L : List a.V), a.wires.xs.length ≤ 1 + 6*binaryLength Q ∧
      a.gates.xs.length ≤ 2 + 8*binaryLength Q ∧ L.length = Q.length ∧
      ∀ j, card {y : Labellings a // ones a L y.val = j} = (Q[j]?).getD 0 :=
  ⟨binaryNet Q,binaryMarks Q,(binary_size Q).1,(binary_size Q).2.1,
    (binary_size Q).2.2,binary_histogram Q⟩

#print axioms binary_histogram
#print axioms binary_size
#print axioms binary_polynomials
end Count.Profile
