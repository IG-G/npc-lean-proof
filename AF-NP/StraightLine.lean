import CircuitSAT

/-!
Straight-line NAND circuits with two types of input.
Input bits are supplied, certificate bits are unrestricted. A numbered
gate can read either kind of input and any lower-numbered gate.
The output may be any wire, including a direct input when there are no gates.
-/
namespace CircuitSAT

abbrev Wire (A B : Type) (n : Nat) := A ⊕ B ⊕ Fin n
abbrev Row (A : Type) (n : Nat) := A ⊕ Fin n ⊕ Unit

structure Circuit (A B : Type) (n : Nat) where
  arg : Fin n → Bool → Wire A B n
  before : ∀ i j k, arg i j = .inr (.inr k) → k.val < i.val
  out : Wire A B n

namespace Circuit
variable {A B : Type} {n : Nat} (c : Circuit A B n) (input : A → Bool)
  (cert : B → Bool)

/-- Ground the supplied bits and require the output to be true. -/
def network : Network (Wire A B n) (Row A n) where
  gate
    | .inl a => .pin (.inl a) (input a)
    | .inr (.inl i) => .nand (c.arg i false) (c.arg i true) (.inr (.inr i))
    | .inr (.inr _) => .pin c.out true

private def read (buf : Array Bool) : Wire A B n → Bool
  | .inl a => input a
  | .inr (.inl b) => cert b
  | .inr (.inr i) => buf[i.val]?.getD false

/-- Each step appends one bit. Evaluation takes exactly n steps.
The extra branch makes the recursion total past the end of the circuit. -/
def steps : Nat → Array Bool
  | 0 => #[]
  | t+1 =>
    let buf := steps t
    buf.push (if h : t < n then
      let i : Fin n := ⟨t,h⟩
      !(read input cert buf (c.arg i false) && read input cert buf (c.arg i true))
    else false)

theorem steps_size (t : Nat) : (c.steps input cert t).size = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [steps, Array.size_push, ih]

def values : Wire A B n → Bool := read input cert (c.steps input cert n)

def eval : Bool := c.values input cert c.out

private theorem stable (i : Fin n) (t u : Nat) (lt : i.val < t) (le : t ≤ u) :
    (c.steps input cert u)[i.val]? = (c.steps input cert t)[i.val]? := by
  induction le with
  | refl => rfl
  | step tu ih =>
    rw [steps, Array.getElem?_push, steps_size, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt tu))]
    exact ih

private theorem arg_value (i : Fin n) (j : Bool) :
    c.values input cert (c.arg i j) =
    read input cert (c.steps input cert i.val) (c.arg i j) := by
  cases h : c.arg i j with
  | inl a => rfl
  | inr x =>
    cases x with
    | inl b => rfl
    | inr k =>
      simp only [values, read, c.stable input cert k i.val n (c.before i j k h) (Nat.le_of_lt i.isLt)]

theorem gate_value (i : Fin n) :
    c.values input cert (.inr (.inr i)) =
      !(c.values input cert (c.arg i false) && c.values input cert (c.arg i true)) := by
  rw [arg_value, arg_value]
  change ((c.steps input cert n)[i.val]?).getD false = _
  rw [stable _ _ _ i (i.val+1) n (Nat.lt_succ_self _) i.isLt, steps, Array.getElem?_push,
      steps_size, ite_eq_left rfl, dite_eq_left i.isLt]
  rfl

/-- A consistent table on the same inputs agrees at every gate. -/
theorem unique (v : Wire A B n → Bool)
    (hin : ∀ a, v (.inl a) = input a)
    (hcert : ∀ b, v (.inr (.inl b)) = cert b)
    (hg : ∀ i, v (.inr (.inr i)) = !(v (c.arg i false) && v (c.arg i true))) :
    v = c.values input cert := by
  let rec gates (i : Fin n) : v (.inr (.inr i)) = c.values input cert (.inr (.inr i)) := by
    have old (j : Bool) : v (c.arg i j) = c.values input cert (c.arg i j) := by
      cases h : c.arg i j with
      | inl a => exact hin a
      | inr x =>
        cases x with
        | inl b => exact hcert b
        | inr k => exact gates k
    rw [hg,gate_value,old,old]
  termination_by i.val
  decreasing_by exact c.before i j k h
  funext w
  cases w with
  | inl a => exact hin a
  | inr x =>
    cases x with
    | inl b => exact hcert b
    | inr i => exact gates i

theorem correct :
    (∃ cert : B → Bool, c.eval input cert = true) ↔ (c.network input).Sat := by
  constructor
  · rintro ⟨bits,ok⟩
    refine ⟨c.values input bits, ?_⟩
    rintro (a | i | u)
    · rfl
    · exact c.gate_value input bits i
    · exact ok
  · rintro ⟨v,hv⟩
    let bits (b : B) := v (.inr (.inl b))
    have same := c.unique input bits v (fun a => hv (.inl a)) (fun _ => rfl)
      (fun i => hv (.inr (.inl i)))
    refine ⟨bits,?_⟩
    rw [eval, ← same]
    exact hv (.inr (.inr ()))

theorem sat_iff :
    (∃ cert : B → Bool, c.eval input cert = true) ↔ GraphSAT.Sat (c.network input).formula :=
  (c.correct input).trans (c.network input).correct

/-- The gate indices and the distinguished output row use fixed orders. -/
def indices (length : Nat) : Lift.Cover (Fin length) :=
  ⟨List.finRange length, List.nodup_finRange length, List.mem_finRange⟩

def outputRow : Lift.Cover Unit := ⟨[()], by decide, by intro x; simp⟩

def wires (inputs : Lift.Cover A) (bits : Lift.Cover B) (count : Nat) :
    Lift.Cover (Wire A B count) :=
  GraphSAT.combine inputs (GraphSAT.combine bits (indices count))

def rows (inputs : Lift.Cover A) (count : Nat) : Lift.Cover (Row A count) :=
  GraphSAT.combine inputs (GraphSAT.combine (indices count) outputRow)

theorem wire_count (inputs : Lift.Cover A) (bits : Lift.Cover B) (count : Nat) :
    (wires inputs bits count).xs.length = inputs.xs.length + bits.xs.length + count := by
  simp only [wires, GraphSAT.combine_length, indices, List.length_finRange, Nat.add_assoc]

theorem row_count (inputs : Lift.Cover A) (count : Nat) :
    (rows inputs count).xs.length = inputs.xs.length + count + 1 := by
  simp only [rows, GraphSAT.combine_length, indices, List.length_finRange, outputRow,
    List.length_cons, List.length_nil, Nat.add_assoc]

theorem clause_count (inputs : Lift.Cover A) (count : Nat) :
    (Network.clauses (rows inputs count)).xs.length = 3 * (inputs.xs.length + count + 1) := by
  rw [Network.clause_count, row_count]

#print axioms gate_value
#print axioms unique
#print axioms correct
#print axioms sat_iff
#print axioms wire_count
#print axioms clause_count

end Circuit
end CircuitSAT
