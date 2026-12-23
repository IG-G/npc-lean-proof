import ProfileGenus

/-! Common definitions for the six-pair construction of six-coefficient profiles.
All distances count the step into the next marker. -/
namespace Six

abbrev I := Fin 12
abbrev Vec := I → Nat

def mate : I → I
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 11
  | 7 => 10
  | 8 => 9
  | 9 => 8
  | 10 => 7
  | _ => 6

@[simp] theorem mate_mate : ∀ i, mate (mate i) = i := by decide

variable {A : Type}

def iter (f : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => f (iter f n x)

theorem iter_add (f : A → A) (i j : Nat) (x : A) :
    iter f (i+j) x = iter f j (iter f i x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, iter, ih]; rfl

structure Arcs (f : A → A) (m : I → A) (s : I → I) (d : Vec) : Prop where
  pos : ∀ i, 0 < d i
  stop : ∀ i, iter f (d i) (m i) = m (s i)
  inside : ∀ i j, 0 < j → j < d i → ∀ u, iter f j (m i) ≠ m u

def Covered (f : A → A) (m : I → A) := ∀ x, ∃ i j, iter f j (m i) = x

def Hits (f : A → A) (m : I → A) := ∀ x, ∃ j i, iter f j x = m i

structure Target (C : A → A) (m : I → A) : Prop where
  inj : Function.Injective m
  swap : ∀ i, C (m i) = m (mate i)
  fix : ∀ x, (∀ i, x ≠ m i) → C x = x

structure Pat where
  s : List Nat
  r : List Nat
  rows : List (List Nat)
  deriving DecidableEq, Repr

def Pat.ret (p : Pat) (i : I) : I := Fin.ofNat 12 (p.s[i.val]?.getD 0)

def Pat.seg (p : Pat) (q : Vec) (i : I) : Nat := p.r[i.val]?.getD 0 + 3*q i

def cost (d : Vec) (w : List Nat) := (w.map fun j => d (Fin.ofNat 12 j)).sum

def Fits (p : Pat) (q e : Vec) : Prop :=
  ∀ i : I, cost (p.seg q) (p.rows[i.val]?.getD []) = 3 * e i

end Six
