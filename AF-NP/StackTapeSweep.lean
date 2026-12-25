import StackTapeCells
import StackCore

/-!
One stack instruction on one tape. To push, carry a displaced bit to the
right until the first empty slot, then return to the mark. To pop, seek
that empty slot first and carry symbols back to the left. This also covers
an empty stack. A turn at the mark always clears it.
-/
namespace TreeTime.StackTape
open Stack

variable {k : Nat} {S : Type} (m : Machine k S)

abbrev State (k : Nat) (S : Type) := S × Mode k
abbrev Tape (k : Nat) := Nat → Column k
abbrev Config (k : Nat) (S : Type) := TapeMachine.Config (State k S) (Cell k)

def data (x : Bank k) : Tape k := fun j i => (x i)[j]?

def frame (s : S) (phase : Mode k) (j : Nat) (mark : Bool) (a : Tape k) : Config k S :=
  ⟨j,(s,phase),fun p => (a p,if p = 0 then mark else false)⟩

def ready (s : S) (x : Bank k) : Config k S :=
  frame s .ready 0 false (data x)

def load (b : Option Bool) : Cell k := (fun i => if i = 0 then b else none,false)

def issue (s : S) (a : Cell k) : Op k → Action (State k S) (Cell k)
  | .nop => ⟨(s,.ready),a,.stay⟩
  | .push i b => ⟨(s,.push i b),(a.1,true),.stay⟩
  | .pop i => ⟨(s,.seek i),(a.1,true),.stay⟩

def step (q : State k S) (a : Cell k) (b : Bool) : Action (State k S) (Cell k) :=
  let s := q.1
  match q.2 with
  | .ready =>
    match m.stop s with
    | some _ => ⟨q,a,.stay⟩
    | none =>
      let d := m.step s a.1 b
      issue d.1 a d.2
  | .push i c =>
    let w := (set a.1 i (some c),a.2)
    match a.1 i with
    | none => ⟨(s,.back),w,.stay⟩
    | some t => ⟨(s,.push i t),w,.right⟩
  | .back =>
    if a.2 then ⟨(s,.ready),(a.1,false),.stay⟩ else ⟨q,a,.left⟩
  | .seek i =>
    match a.1 i with
    | none =>
      if a.2 then ⟨(s,.ready),(a.1,false),.stay⟩ else ⟨(s,.pull i none),a,.left⟩
    | some _ => ⟨q,a,.right⟩
  | .pull i c =>
    let w := (set a.1 i c,false)
    if a.2 then ⟨(s,.ready),w,.stay⟩ else ⟨(s,.pull i (a.1 i)),w,.left⟩

def accept (q : State k S) : Bool :=
  match q.2 with
  | .ready => decide (m.stop q.1 = some true)
  | _ => false

def machine : TapeMachine (State k S) (Cell k) where
  states := GraphSlots.cross m.states (modes k)
  alphabet := cells k
  start := (m.start,.ready)
  blank := load none
  input b := load (some b)
  step := step m
  accept := accept m

theorem det (hd : m.Det) (q : State k S) (a : Cell k) :
    (machine m).step q a false = (machine m).step q a true := by
  unfold Machine.Det at hd
  simp only [machine,step,hd]

theorem accept_ready (s : S) (x : Bank k) :
    (machine m).accept (ready s x).state = true ↔ m.stop s = some true := by
  simp [machine,accept,ready,frame]

theorem absorbing (q : State k S) (a : Cell k) (b : Bool)
    (h : (machine m).accept q = true) :
    (machine m).step q a b = ⟨q,a,.stay⟩ := by
  rcases q with ⟨s,phase⟩
  cases phase <;> simp [machine,accept] at h
  simp [machine,step,h]

theorem input_inj : Function.Injective (machine m).input := by
  intro b c h
  simpa [machine,load] using congrArg (fun x : Cell k => x.1 0) h

theorem input_ne (b : Bool) : (machine m).input b ≠ (machine m).blank := by
  intro h
  have := congrArg (fun x : Cell k => x.1 0) h
  simp [machine,load] at this

theorem initial_eq (w : Bits) :
    (machine m).initial w = ready m.start (initial k w) := by
  unfold TapeMachine.initial ready frame
  congr 1
  funext j
  by_cases lt : j < w.length
  · simp only [machine,load,lt,↓reduceDIte,ite_self]
    congr 1
    funext i
    by_cases h : i = 0 <;> simp [data,initial,h,List.getElem?_eq_getElem lt]
  · simp only [machine,load,lt,↓reduceDIte,ite_self]
    congr 1
    funext i
    by_cases h : i = 0 <;> simp [data,initial,h,List.getElem?_eq_none (Nat.le_of_not_gt lt)]

/-- A deterministic part of a computation, starting after any prefix. -/
def Sweep (c d : Config k S) (n : Nat) :=
  ∀ (w : Bits) (z : Nat → Bool) (t : Nat), (machine m).run w z t = c →
    (machine m).run w z (t+n) = d

variable {m} {a b c : Config k S} {h n : Nat}

theorem Sweep.trans (p : Sweep m a b h) (q : Sweep m b c n) : Sweep m a c (h+n) := by
  intro w z t start
  rw [← Nat.add_assoc]
  exact q w z _ (p w z t start)

theorem one (p : ∀ v, (machine m).advance a v = b) : Sweep m a b 1 := by
  intro w z t start
  rw [TapeMachine.run,start]
  exact p _

/-- A local transition may replace exactly one column. -/
theorem move {s r : S} {phase next : Mode k} {j : Nat} {mark flag : Bool}
    {x y : Tape k} {b : Bool} (dir : Direction)
    (ins : step m (s,phase) (x j,if j = 0 then mark else false) b =
      ⟨(r,next),(y j,if j = 0 then flag else false),dir⟩)
    (same : ∀ p, p ≠ j → x p = y p) (keep : j ≠ 0 → mark = flag) :
    (machine m).advance (frame s phase j mark x) b =
      frame r next (TapeMachine.position j dir) flag y := by
  simp only [TapeMachine.advance,machine,frame,ins]
  congr 1
  funext p
  by_cases eq : p = j
  · subst p; simp
  · rw [ite_eq_right eq,same p eq]
    by_cases z : p = 0
    · subst p; rw [keep (Ne.symm eq)]
    · simp [z]


variable (m)

/-- The return sweep erases the mark on its last transition. -/
theorem back (s : S) (x : Tape k) (j : Nat) :
    Sweep m (frame s .back j true x) (frame s .ready 0 false x) (j+1) := by
  induction j with
  | zero =>
    apply one
    intro b
    exact move .stay (by rfl) (fun _ _ => rfl) (by simp)
  | succ j ih =>
    rw [show j+1+1 = 1+(j+1) by omega]
    refine Sweep.trans (one ?_) ih
    intro b
    exact move .left (by rfl) (fun _ _ => rfl) (fun _ => rfl)

/-- The left of the head has been shifted. The right of the head is
unchanged. The next bit of the new column is carried in finite control. -/
theorem carry (s : S) (x y : Tape k) (i : Reg k) (n : Nat)
    (change : ∀ j, set (x j) i (y j i) = y j)
    (shift : ∀ j, y (j+1) i = x j i)
    (live : ∀ j, j < n → ∃ b, x j i = some b)
    (empty : x n i = none)
    (j d : Nat) (len : j + d = n) (b : Bool) (slot : y j i = some b) :
    Sweep m (frame s (.push i b) j true (mix y x j))
      (frame s .back n true (mix y x (n+1))) (d+1) := by
  induction d generalizing j b with
  | zero =>
    simp only [Nat.add_zero] at len
    subst j
    apply one
    intro v
    refine move .stay ?_ (fun _ ne => (mix_step ne).symm) (fun _ => rfl)
    have h := change n
    rw [slot] at h
    simp [step,mix,empty,h]
  | succ d ih =>
    obtain ⟨c,hc⟩ := live j (by omega)
    rw [show d+1+1 = 1+(d+1) by omega]
    refine Sweep.trans (one ?_) (ih (j+1) (by omega) c ((shift j).trans hc))
    intro v
    refine move .right ?_ (fun _ ne => (mix_step ne).symm) (fun _ => rfl)
    have h := change j
    rw [slot] at h
    simp [step,mix,hc,h]

/-- At each step of the reverse shift, the original prefix still
occupies the columns up to and including the head. -/
theorem pull (s : S) (x y : Tape k) (i : Reg k)
    (change : ∀ j, set (x j) i (y j i) = y j)
    (shift : ∀ j, y j i = x (j+1) i) (j : Nat) :
    Sweep m (frame s (.pull i (y j i)) j true (mix x y (j+1)))
      (frame s .ready 0 false y) (j+1) := by
  induction j with
  | zero =>
    apply one
    intro b
    refine move .stay ?_ (fun p ne => ?_) (by simp)
    · simp [step,mix,change]
    · simp [mix, show ¬p < 1 by omega]
  | succ j ih =>
    conv => arg 4; rw [show j+1+1 = 1+(j+1) by omega]
    refine Sweep.trans (one ?_) ih
    intro b
    refine move .left ?_ (fun _ ne => mix_step ne) (fun _ => rfl)
    simp [step,mix,change,shift j]

theorem seek (s : S) (x : Tape k) (i : Reg k) (n : Nat)
    (live : ∀ j, j < n → ∃ b, x j i = some b) :
    Sweep m (frame s (.seek i) 0 true x) (frame s (.seek i) n true x) n := by
  induction n with
  | zero => exact fun _ _ _ h => h
  | succ n ih =>
    obtain ⟨c,hc⟩ := live n (Nat.lt_succ_self _)
    refine Sweep.trans (ih (fun j lt => live j (by omega))) (one ?_)
    intro b
    exact move .right (by simp [step,hc]) (fun _ _ => rfl) (fun _ => rfl)

end TreeTime.StackTape
