import Prefix

/-!
Bit stacks for the operations needed on serialized trees. The head of a list
is the top. Each scan step examines only empty flags and top symbols. The
result includes the number of charged operations. No counter, apart from
the accounting component, needs arithmetic on binary integers.
-/
namespace TreeTime.Prefix

private def charge {α : Type} (n : Nat) (r : α × Nat) := (r.1,n + r.2)

/-- Move the copied prefix to a fresh stack to restore the original order. -/
private def restore : List Bool → List Bool → List Bool × Nat
  | [], dst => (dst,1)
  | b :: src, dst => charge 2 (restore src (b :: dst))

private theorem restore_spec (src dst : List Bool) :
    restore src dst = (src.reverse ++ dst,2 * src.length + 1) := by
  induction src generalizing dst with
  | nil => rfl
  | cons b src ih =>
    simp [restore,charge,ih]
    omega

/-- A leaf pops one pending node. A fork replaces one node by two,
so only one push is needed. Truncation returns an empty first stack.
Charge four units per step for tests, reading, copying and updating
the counter. At completion the untouched suffix is returned directly. -/
private def scan : List Bool → List Unit → List Bool → (List Bool × List Bool) × Nat
  | xs, [], acc =>
    let r := restore acc []
    ((r.1,xs),r.2 + 1)
  | [], _ :: _, _ => (([],[]),2)
  | b :: xs, _ :: p, acc =>
    charge 4 (scan xs (if b then () :: () :: p else p) (b :: acc))

def split (w : List Bool) : (List Bool × List Bool) × Nat :=
  scan w [()] []

private theorem scan_bits (a : D) (tail : List Bool) (p : List Unit) (acc : List Bool) :
    scan (a.bits ++ tail) (() :: p) acc =
      charge (4 * a.size) (scan tail p (a.bits.reverse ++ acc)) := by
  induction a generalizing tail p acc with
  | nil => rfl
  | pair a b ha hb =>
    rw [D.bits,List.cons_append,List.append_assoc,scan]
    simp only [↓reduceIte]
    rw [ha,hb]
    simp [charge]
    omega

theorem split_bits (a : D) (tail : List Bool) :
    (split (a.bits ++ tail)).1 = (a.bits,tail) := by
  simp [split,scan_bits,scan,restore_spec,charge]

theorem split_exact (a : D) (tail : List Bool) :
    (split (a.bits ++ tail)).2 = 6 * a.size + 2 := by
  rw [split,scan_bits]
  simp only [charge,scan,restore_spec,List.length_append,List.length_reverse,
    D.bits_length,List.length_nil]
  omega

theorem split_cost (a : D) (tail : List Bool) :
    (split (a.bits ++ tail)).2 ≤ 8 * a.size + 8 := by
  rw [split_exact]
  omega

private theorem scan_bound (w : List Bool) (p : List Unit) (acc : List Bool) :
    (scan w p acc).2 ≤ 6 * w.length + 2 * acc.length + 2 := by
  induction w generalizing p acc with
  | nil =>
    cases p <;> simp [scan,restore_spec]
  | cons b xs ih =>
    cases p with
    | nil => simp [scan,restore_spec]
    | cons h p =>
      have t := ih (if b then () :: () :: p else p) (b :: acc)
      simp only [scan,charge,List.length_cons] at t ⊢
      omega

theorem split_cost_raw (bs : List Bool) :
    (split bs).2 ≤ 8 * bs.length + 8 := by
  have t := scan_bound bs [()] []
  unfold split
  simp only [List.length_nil] at t
  omega

-- If no tree can be read, even the first pending node remains
-- unfinished. This stronger statement is stable under nested forks.
private theorem decompose (bs : List Bool) :
    (∃ (d : D) (tail : List Bool), bs = d.bits ++ tail) ∨
    (∀ p acc, (scan bs (() :: p) acc).1 = ([],[])) := by
  cases bs with
  | nil => exact .inr (fun _ _ => rfl)
  | cons h xs =>
    cases h with
    | false => exact .inl ⟨.nil,xs,rfl⟩
    | true =>
      rcases decompose xs with ⟨a,ys,eq⟩ | unfinished
      · have lt : ys.length < (true :: xs).length := by
          rw [eq,List.length_cons,List.length_append]
          omega
        rcases decompose ys with ⟨b,zs,hb⟩ | unfinished
        · exact .inl ⟨.pair a b,zs,by rw [eq,hb,D.bits,List.cons_append,List.append_assoc]⟩
        · right
          intro p acc
          rw [eq,scan]
          simp only [↓reduceIte,scan_bits,charge]
          exact unfinished _ _
      · right
        intro p acc
        exact unfinished (() :: p) (true :: acc)
termination_by bs.length
decreasing_by all_goals simp_all <;> omega

/-- Only the prefix's nonemptiness and the suffix's emptiness are
tested. Both are stack-top tests after the single call to split. -/
def valid (bs : List Bool) : Bool :=
  match (split bs).1 with
  | (_ :: _, []) => true
  | _ => false

private theorem valid_tail (d : D) (tail : List Bool) :
    valid (d.bits ++ tail) = true ↔ tail = [] := by
  rw [valid,split_bits]
  cases d <;> cases tail <;> simp [D.bits]

theorem valid_iff (bs : List Bool) : valid bs = true ↔ ∃ z : D, bs = z.bits := by
  constructor
  · intro h
    rcases decompose bs with ⟨d,tail,rfl⟩ | bad
    · exact ⟨d,by rw [(valid_tail d tail).mp h,List.append_nil]⟩
    · rw [valid,split,bad [] []] at h
      contradiction
  · rintro ⟨z,rfl⟩
    simpa using (valid_tail z []).mpr rfl

/-- Equality and length order in one left-to-right pass. The flag
remembers whether all bits seen so far agreed. Length order only depends
on which stack runs out first. -/
private def check : List Bool → List Bool → Bool → (Bool × Bool) × Nat
  | [], [], same => ((same,true),2)
  | [], _ :: _, _ => ((false,true),2)
  | _ :: _, [], _ => ((false,false),2)
  | a :: xs, b :: ys, same =>
    charge 5 (check xs ys (same && decide (a = b)))

def compare (x y : List Bool) : (Bool × Bool) × Nat := check x y true

private theorem check_ok (x y : List Bool) (same : Bool) :
    (check x y same).1 = (same && decide (x = y), decide (x.length ≤ y.length)) := by
  induction x generalizing y same with
  | nil => cases y <;> simp [check]
  | cons a xs ih =>
    cases y with
    | nil => simp [check]
    | cons b ys => simp [check,charge,ih,Bool.and_assoc]

theorem compare_ok (x y : List Bool) :
    (compare x y).1 = (decide (x = y),decide (x.length ≤ y.length)) := by
  simp [compare,check_ok]

private theorem check_bound (x y : List Bool) (same : Bool) :
    (check x y same).2 ≤ 5 * x.length + 2 := by
  induction x generalizing y same with
  | nil => cases y <;> simp [check]
  | cons a xs ih =>
    cases y with
    | nil => simp [check]
    | cons b ys =>
      have t := ih ys (same && decide (a = b))
      simp only [check,charge,List.length_cons]
      omega

theorem true_cost (y : List Bool) :
    (compare [true,false,false] y).2 ≤ 17 :=
  check_bound _ _ _

theorem compare_cost (x y : List Bool) :
    (compare x y).2 ≤ 8 * (x.length + y.length) + 8 := by
  have h := check_bound x y true
  unfold compare
  omega

#print axioms split_bits
#print axioms split_cost
#print axioms split_cost_raw
#print axioms valid_iff
#print axioms compare_ok
#print axioms compare_cost
end TreeTime.Prefix
