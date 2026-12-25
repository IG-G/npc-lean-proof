import Tape
import TileTime
import TreeCost

/-! A square of side T + 1 suffices for T steps, independently of the
input length. A row has one choice bit shared by all sites. One Boolean
for each possible marked or unmarked symbol records the cell value. -/
namespace TreeTime.TapeMachine
open GraphSlots
variable {S A : Type} (m : TapeMachine S A)

inductive View where
  | prev | here | next | later

inductive Port (S A : Type) where
  | first | last | zero | live | bit | choice
  | atCell (d : View) (c : Cell S A)

abbrev Axis (T : Nat) := Fin (T+1)
abbrev Site (T : Nat) := Axis T × Axis T
abbrev Name (S A : Type) (T : Nat) := Axis T ⊕ Site T × Cell S A

def cells : Lift.Cover (Cell S A) :=
  cross m.alphabet (GraphSAT.combine CircuitSAT.Circuit.outputRow m.states)

def ports : List (Port S A) :=
  [.first,.last,.zero,.live,.bit,.choice] ++
    m.cells.xs.map (.atCell .prev) ++ m.cells.xs.map (.atCell .here) ++
    m.cells.xs.map (.atCell .next) ++ m.cells.xs.map (.atCell .later)

theorem port_all (p : Port S A) : p ∈ m.ports := by
  cases p with
  | atCell d c => cases d <;> simp [ports,m.cells.all]
  | _ => simp [ports]

variable {T : Nat}

def prev (j : Axis T) : Axis T := ⟨j.val-1, by omega⟩
def next (j : Axis T) : Axis T :=
  ⟨if j.val + 1 < T+1 then j.val + 1 else j.val, by split <;> omega⟩

def loc (s : Site T) : View → Site T
  | .prev => (s.1,prev s.2)
  | .here => s
  | .next => (s.1,next s.2)
  | .later => (next s.1,s.2)

def inputBit (w : List Bool) (j : Nat) : Bool := if h : j < w.length then w[j] else false

def probe (w : List Bool) (s : Site T) : Port S A → Name S A T ⊕ Bool
  | .first => .inr (decide (s.1.val = 0))
  | .last => .inr (decide (s.1.val = T))
  | .zero => .inr (decide (s.2.val = 0))
  | .live => .inr (decide (s.2.val < w.length))
  | .bit => .inr (inputBit w s.2.val)
  | .choice => .inl (.inl s.1)
  | .atCell d v => .inl (.inr (loc s d,v))

def final (v : Cell S A) : Prop :=
  match v.2 with
  | .inl _ => True
  | .inr q => m.accept q = true

def startCell (a : Port S A → Bool) : Cell S A :=
  (if a .live then m.input (a .bit) else m.blank, if a .zero then .inr m.start else .inl ())

variable [DecidableEq S] [DecidableEq A]

def cellKey : Key (Cell S A) where
  code c := D.num (m.cells.xs.idxOf c)
  inj := by
    intro i j h
    have eq := D.num_inj h
    have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (m.cells.all i))
    have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (m.cells.all j))
    simp only [eq] at a
    exact a.symm.trans b

def square (T : Nat) (w : List Bool) : Grid (Port S A) where
  V := Name S A T
  Q := Site T
  v := (Key.fin (T+1)).sum (((Key.fin (T+1)).prod (Key.fin (T+1))).prod m.cellKey)
  q := (Key.fin (T+1)).prod (Key.fin (T+1))
  vs := GraphSAT.combine (Lift.Cover.fin (T+1))
    (cross (cross (Lift.Cover.fin (T+1)) (Lift.Cover.fin (T+1))) m.cells)
  qs := cross (Lift.Cover.fin (T+1)) (Lift.Cover.fin (T+1))
  arg := probe w

def shows (a : Port S A → Bool) (d : View) (v : Cell S A) :=
  ∀ c, a (.atCell d c) = decide (c = v)

theorem shows_unique {a : Port S A → Bool} {d : View} {v u : Cell S A}
    (h : shows a d v) (k : shows a d u) : v = u :=
  of_decide_eq_true ((k v).symm.trans ((h v).trans (decide_eq_true rfl)))

/-- The transition implication uses no assumption about an arbitrary
candidate row. Validity propagates from the forced initial row. -/
def legal (a : Port S A → Bool) :=
  (a .first = true → shows a .here (m.startCell a)) ∧
  (a .last = false → ∀ l c r,
    shows a .prev l → shows a .here c → shows a .next r →
    shows a .later (m.update (a .choice) (a .zero) l c r)) ∧
  (a .last = true → ∀ c, shows a .here c → m.final c)

def localBits (w : List Bool) (v : Name S A T → Bool) (s : Site T) :=
  Block.read v id ∘ probe w s

omit [DecidableEq S] [DecidableEq A] in
theorem start_cell (w : List Bool) (v : Name S A T → Bool) (s : Site T) :
    m.startCell (localBits w v s) = cell (m.initial w) s.2.val := by
  simp [startCell,localBits,probe,Block.read,initial,cell,inputBit]
  split <;> simp_all

def tableau (w : List Bool) (z : Nat → Bool) : Name S A T → Bool
  | .inl t => z t.val
  | .inr ((t,j),v) => decide (v = cell (m.run w z t.val) j.val)

theorem complete (w : List Bool) (h : m.At w T) : (m.square T w).Sat m.legal := by
  obtain ⟨z,ok⟩ := h
  let v : Name S A T → Bool := m.tableau w z
  refine ⟨v,?_⟩
  rintro ⟨t,j⟩
  let a := localBits w v (t,j)
  have here : shows a .here (cell (m.run w z t.val) j.val) := fun _ => rfl
  change m.legal a
  refine ⟨?_,?_,?_⟩
  · intro first
    have et : t.val = 0 := of_decide_eq_true first
    rw [show a = localBits w v (t,j) from rfl, start_cell]
    rw [et,run] at here
    exact here
  · intro more l c r hl hc hr
    have ne : t.val ≠ T := of_decide_eq_false more
    have lt : t.val < T := by omega
    have lft : shows a .prev (cell (m.run w z t.val) (prev j).val) := fun _ => rfl
    have rgt : shows a .next (cell (m.run w z t.val) (next j).val) := fun _ => rfl
    rw [shows_unique hl lft,shows_unique hc here,shows_unique hr rgt]
    change shows a .later (m.update (z t.val) (decide (j.val = 0)) _ _ _)
    have bound := Nat.lt_trans (Nat.lt_succ_of_le (m.head_le w z t.val)) (Nat.succ_lt_succ lt)
    dsimp only [prev,next]
    rw [m.update_cell _ _ _ (T+1) j.isLt bound]
    intro k
    change decide (k = cell (m.run w z (next t).val) j.val) = _
    rw [show (next t).val = t.val+1 from ite_eq_left (Nat.succ_lt_succ lt), run]
  · intro last c hc
    have et : t.val = T := of_decide_eq_true last
    rw [shows_unique hc here,et]
    unfold cell
    split <;> first | exact ok | trivial

theorem sound (w : List Bool) (h : (m.square T w).Sat m.legal) : m.At w T := by
  obtain ⟨v,hv⟩ := h
  change Name S A T → Bool at v
  change ∀ s : Site T, m.legal (localBits w v s) at hv
  let z (t : Nat) := if ht : t < T+1 then v (.inl ⟨t,ht⟩) else false
  have invariant (t : Nat) (lt : t < T+1) (j : Axis T) :
      shows (localBits w v (⟨t,lt⟩,j)) .here (cell (m.run w z t) j.val) := by
    induction t generalizing j with
    | zero =>
      have first := (hv (⟨0,lt⟩,j)).1 rfl
      rw [start_cell] at first
      exact first
    | succ t ih =>
      have prevTime : t < T+1 := by omega
      let i : Axis T := ⟨t,prevTime⟩
      let a := localBits w v (i,j)
      have more : a .last = false := decide_eq_false (show t ≠ T by omega)
      have l : shows a .prev (cell (m.run w z t) (prev j).val) := ih prevTime (prev j)
      have c : shows a .here (cell (m.run w z t) j.val) := ih prevTime j
      have r : shows a .next (cell (m.run w z t) (next j).val) := ih prevTime (next j)
      have step := (hv (i,j)).2.1 more _ _ _ l c r
      have head := Nat.lt_of_le_of_lt (m.head_le w z t) prevTime
      have val : localBits w v (i,j) .choice = z t := by
        unfold z
        rw [dite_eq_left prevTime]
        rfl
      rw [val] at step
      change shows a .later (m.update (z t) (decide (j.val = 0)) _ _ _) at step
      dsimp only [prev,next] at step
      rw [m.update_cell _ _ _ (T+1) j.isLt head] at step
      have time : next i = ⟨t+1,lt⟩ := Fin.ext (ite_eq_left lt)
      intro k
      have read := step k
      change v (.inr ((next i,j),k)) = _ at read
      rw [time] at read
      exact read
  let last : Axis T := ⟨T,Nat.lt_succ_self _⟩
  let head : Axis T := ⟨(m.run w z T).head,Nat.lt_succ_of_le (m.head_le w z T)⟩
  have ok := (hv (last,head)).2.2 (decide_eq_true (show T = T from rfl))
    _ (invariant T (Nat.lt_succ_self _) head)
  refine ⟨z,?_⟩
  simpa only [head,cell,↓reduceIte,final] using ok

theorem accepts_iff (w : List Bool) (T : Nat) :
    m.Accepts w T ↔ (m.stop.square T w).Sat m.stop.legal :=
  (m.stop_iff w T).trans ⟨m.stop.complete w,m.stop.sound w⟩

#print axioms complete
#print axioms sound
#print axioms accepts_iff
end TreeTime.TapeMachine
