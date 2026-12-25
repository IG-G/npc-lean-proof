import StackTapeSweep

/-!
The instruction boundaries are exact, including the contents of every
unused tape cell. A push onto a stack of height h takes 2h+3 transitions,
a pop takes 2h+2, and an instruction that changes no stack takes one.
-/
namespace TreeTime.StackTape
open Stack

variable {k : Nat} {S : Type} (m : Machine k S)

private theorem data_live (x : Bank k) (i : Reg k) (j : Nat) (lt : j < (x i).length) :
    ∃ b, data x j i = some b := ⟨_,List.getElem?_eq_getElem lt⟩

private theorem data_empty (x : Bank k) (i : Reg k) :
    data x (x i).length i = none :=
  List.getElem?_eq_none (Nat.le_refl _)

theorem push (s : S) (x : Bank k) (i : Reg k) (b : Bool) :
    Sweep m (frame s (.push i b) 0 true (data x))
      (ready s ((Op.push i b).apply x)) (2*(x i).length + 2) := by
  let y := (Op.push i b).apply x
  have change (j : Nat) : set (data x j) i (data y j i) = data y j := by
    funext p
    by_cases h : p = i <;> simp [data,set,y,Op.apply,h]
  have shift (j : Nat) : data y (j+1) i = data x j i := by
    simp [data,y,Op.apply]
  have last : mix (data y) (data x) ((x i).length+1) = data y := by
    apply mix_finish
    intro j ge
    funext p
    by_cases h : p = i
    · subst p
      simp only [data,y,Op.apply,↓reduceIte]
      rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
    · simp [data,y,Op.apply,h]
  have c := carry m s (data x) (data y) i (x i).length change shift
    (data_live x i) (data_empty x i) 0 (x i).length (by omega) b (by simp [data,y,Op.apply])
  rw [mix_zero,last] at c
  rw [show 2*(x i).length + 2 = ((x i).length+1) + ((x i).length+1) by omega]
  exact c.trans (back m s (data y) _)

theorem pop (s : S) (x : Bank k) (i : Reg k) :
    Sweep m (frame s (.seek i) 0 true (data x))
      (ready s ((Op.pop i).apply x)) (2*(x i).length + 1) := by
  let y := (Op.pop i).apply x
  have change (j : Nat) : set (data x j) i (data y j i) = data y j := by
    funext p
    by_cases h : p = i <;> simp [data,set,y,Op.apply,h]
  have shift (j : Nat) : data y j i = data x (j+1) i := by
    simp [data,y,Op.apply]
  have last : mix (data x) (data y) (x i).length = data x := by
    apply mix_finish
    intro j ge
    funext p
    by_cases h : p = i
    · subst p
      rw [shift]
      unfold data
      rw [List.getElem?_eq_none ge,List.getElem?_eq_none (by omega)]
    · simp [data,y,Op.apply,h]
  have empty := data_empty x i
  have f := seek m s (data x) i (x i).length (data_live x i)
  cases eq : (x i).length with
  | zero =>
    rw [eq,mix_zero] at last
    rw [eq] at empty
    unfold ready
    change Sweep m _ (frame s .ready 0 false (data y)) 1
    rw [last]
    apply one
    intro b
    exact move .stay (by simp [step,empty]) (fun _ _ => rfl) (by simp)
  | succ j =>
    rw [eq] at last empty f
    have r := pull m s (data x) (data y) i change shift j
    rw [last,shift j,empty] at r
    rw [show 2*(j+1)+1 = j+1+(1+(j+1)) by omega]
    refine f.trans (Sweep.trans (one ?_) r)
    intro b
    exact move .left (by simp [step,empty]) (fun _ _ => rfl) (fun _ => rfl)

def ticks (x : Bank k) : Op k → Nat
  | .nop => 1
  | .push i _ => 2 * (x i).length + 3
  | .pop i => 2 * (x i).length + 2

def cost (s : S) (x : Bank k) (b : Bool) := ticks x (m.step s (tops x) b).2

theorem cost_pos (s : S) (x : Bank k) (b : Bool) : 0 < cost m s x b := by
  unfold cost
  cases (m.step s (tops x) b).2 <;> simp [ticks]

theorem cost_le (s : S) (x : Bank k) (b : Bool) (bound : Nat)
    (le : ∀ i, (x i).length ≤ bound) : cost m s x b ≤ 2*bound + 3 := by
  unfold cost
  cases (m.step s (tops x) b).2 with
  | nop => simp [ticks]
  | push i a | pop i => have := le i; simp only [ticks]; omega

/-- Only the first transition of a simulated instruction reads a choice.
The rest of the sweep works for any continuation of the same stream. -/
theorem instruction (s : S) (x : Bank k) (go : m.stop s = none)
    (w : Bits) (z : Nat → Bool) (t : Nat)
    (start : (machine m).run w z t = ready s x) :
    (machine m).run w z (t + cost m s x (z t)) =
      ready (m.next s x (z t)).1 (m.next s x (z t)).2 := by
  have top : data x 0 = tops x := by funext i; simp [data,tops,List.head?_eq_getElem?]
  unfold cost Machine.next
  cases out : m.step s (tops x) (z t) with
  | mk r op =>
    cases op with
    | nop =>
      change (machine m).run w z (t + 1) = ready r x
      rw [TapeMachine.run,start]
      exact move .stay (by simp [step,go,top,out,issue]) (fun _ _ => rfl) (fun _ => rfl)
    | push i b =>
      change (machine m).run w z (t + (2*(x i).length+3)) = ready r ((Op.push i b).apply x)
      rw [show t + (2*(x i).length+3) = (t+1) + (2*(x i).length+2) by omega]
      apply push m r x i b w z (t+1)
      rw [TapeMachine.run,start]
      exact move .stay (by simp [step,go,top,out,issue]) (fun _ _ => rfl) (by simp)
    | pop i =>
      change (machine m).run w z (t + (2*(x i).length+2)) = ready r ((Op.pop i).apply x)
      rw [show t + (2*(x i).length+2) = (t+1) + (2*(x i).length+1) by omega]
      apply pop m r x i w z (t+1)
      rw [TapeMachine.run,start]
      exact move .stay (by simp [step,go,top,out,issue]) (fun _ _ => rfl) (by simp)

#print axioms instruction
end TreeTime.StackTape
