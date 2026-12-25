import StackTapeInstruction

/-!
A stack computation gives a one-tape run. Conversely, observing tape
acceptance at any time gives a halting stack computation. In the
deterministic case every choice stream produces the same tape, including
the blank suffix, so the machine is a transducer as well.
-/
namespace TreeTime.StackTape
open Stack

variable {k : Nat} {S : Type} (m : Machine k S)

/-- Acceptance is preserved after any number of further steps. -/
theorem later (w : Bits) (z : Nat → Bool) {t u : Nat} (le : t ≤ u)
    (accepted : (machine m).accept ((machine m).run w z t).state = true) :
    (machine m).accept ((machine m).run w z u).state = true := by
  induction le with
  | refl => exact accepted
  | step _ ih =>
    rw [TapeMachine.run]
    simp only [TapeMachine.advance,absorbing m _ _ _ ih,ih]

theorem stopped (s : S) (x : Bank k) (done : m.stop s ≠ none)
    (w : Bits) (z : Nat → Bool) (t : Nat)
    (h : (machine m).run w z t = ready s x) (n : Nat) :
    (machine m).run w z (t+n) = ready s x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.add_succ,TapeMachine.run,ih]
    obtain ⟨b,eq⟩ := Option.ne_none_iff_exists'.mp done
    exact move .stay (by simp [step,eq]) (fun _ _ => rfl) (fun _ => rfl)

/-- To inspect a finite tape run, finish any sweep still in progress.
Acceptance persists, and each simulated instruction uses at least one
transition. The induction parameter bounds the remaining tape steps. -/
theorem recover (w : Bits) (z : Nat → Bool) (s : S) (x : Bank k) (t n : Nat)
    (start : (machine m).run w z t = ready s x)
    (ok : (machine m).accept ((machine m).run w z (t+n)).state = true) :
    ∃ r y d, m.Steps s x r y d ∧ m.stop r = some true := by
  induction n generalizing s x t with
  | zero =>
    rw [Nat.add_zero,start] at ok
    exact ⟨s,x,0,.refl _ _,(accept_ready m s x).mp ok⟩
  | succ n ih =>
    by_cases go : m.stop s = none
    · have h := instruction m s x go w z t start
      have pos := cost_pos m s x (z t)
      obtain ⟨r,y,d,path,done⟩ := ih _ _ _ h (later m w z (by omega) ok)
      exact ⟨r,y,d+1,.cons (z t) go path,done⟩
    · rw [stopped m s x go w z t start] at ok
      exact ⟨s,x,0,.refl _ _,(accept_ready m s x).mp ok⟩

private theorem prefix_run (w : Bits) (z u : Nat → Bool) (t : Nat)
    (eq : ∀ i, i < t → z i = u i) :
    (machine m).run w z t = (machine m).run w u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [TapeMachine.run,TapeMachine.run,ih (fun i lt => eq i (by omega)),eq t (by omega)]

theorem height (s : S) (x : Bank k) (b : Bool) (bound : Nat)
    (le : ∀ i, (x i).length ≤ bound) (i : Reg k) :
    ((m.next s x b).2 i).length ≤ bound+1 := by
  change (((m.step s (tops x) b).2.apply x) i).length ≤ bound+1
  cases (m.step s (tops x) b).2 with
  | nop => exact Nat.le_succ_of_le (le _)
  | push j a | pop j =>
    have hi := le i
    have hj := le j
    by_cases h : i = j <;> simp [Op.apply,h] <;> omega

/-- At each boundary set exactly one new bit, leaving the preceding run
unchanged. No advice about future choices enters the finite control. -/
theorem execute {s r : S} {x y : Bank k} {n : Nat} (path : m.Steps s x r y n)
    (w : Bits) (z : Nat → Bool) (t : Nat)
    (start : (machine m).run w z t = ready s x)
    (bound : Nat) (le : ∀ i, (x i).length ≤ bound) :
    ∃ u d, d ≤ n * (2*(bound+n)+3) ∧ (machine m).run w u (t+d) = ready r y := by
  induction path generalizing z t bound with
  | refl => exact ⟨z,0,Nat.zero_le _,start⟩
  | @cons s x r y n b go rest ih =>
    let v := fun i => if i = t then b else z i
    have same := prefix_run m w v z t (fun i h => by simp [v,show i ≠ t by omega])
    have first := instruction m s x go w v t (same.trans start)
    rw [show v t = b by simp [v]] at first
    obtain ⟨u,d,hd,finish⟩ := ih v _ first (bound+1) (height m s x b bound le)
    refine ⟨u,cost m s x b+d,?_,by rw [← Nat.add_assoc]; exact finish⟩
    have h := cost_le m s x b bound le
    rw [Nat.succ_mul,show bound+(n+1) = bound+1+n by omega]
    omega

def clock : Poly := Poly.X * (Poly.lit 2 * Poly.X + Poly.lit 3)

theorem realize {w : Bits} {y : Bank k} {n : Nat} (h : m.Halts w true y n) :
    ∃ z t s, t ≤ clock.val (w.length+n) ∧ (machine m).run w z t = ready s y ∧
      m.stop s = some true := by
  obtain ⟨s,path,ok⟩ := h
  have start : (machine m).run w (fun _ => false) 0 = ready m.start (initial k w) :=
    initial_eq m w
  have bound (i : Reg k) : ((initial k w) i).length ≤ w.length := by
    unfold initial
    split <;> simp
  obtain ⟨u,d,time,eq⟩ := execute m path w _ 0 start w.length bound
  rw [Nat.zero_add] at eq
  exact ⟨u,d,s,Nat.le_trans time (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)),eq,ok⟩

theorem deterministic (hd : m.Det) (w : Bits) (a b : Nat → Bool) (t : Nat) :
    (machine m).run w a t = (machine m).run w b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [TapeMachine.run,TapeMachine.run,ih]
    cases a t <;> cases b t <;> simp only [TapeMachine.advance,det m hd]

end TreeTime.StackTape

namespace TreeTime.Stack.Machine
open StackTape

variable {k : Nat} {S : Type} (m : Machine k S)

theorem recognizes :
    ∃ (Q A : Type) (u : TapeMachine Q A) (q : Poly),
      (∀ w t, u.Accepts w t → ∃ y n, m.Halts w true y n) ∧
      ∀ w y n, m.Halts w true y n → u.Accepts w (q.val (w.length+n)) := by
  refine ⟨_,_,machine m,clock,?_,?_⟩
  · rintro w _ ⟨z,t,_,ok⟩
    obtain ⟨s,y,n,path,done⟩ := recover m w z m.start (initial k w) 0 t
      (initial_eq m w) (by rwa [Nat.zero_add])
    exact ⟨y,n,s,path,done⟩
  · intro w y n h
    obtain ⟨z,t,s,time,finish,ok⟩ := realize m h
    exact ⟨z,t,time,by rw [finish,accept_ready]; exact ok⟩

theorem writes (hd : m.Det) :
    ∃ (Q A : Type) (u : TapeMachine Q A) (q : Poly),
      Function.Injective u.input ∧ (∀ b, u.input b ≠ u.blank) ∧
      (∀ s a, u.step s a false = u.step s a true) ∧
      (∀ s a b, u.accept s = true → u.step s a b = ⟨s,a,.stay⟩) ∧
      ∀ w y n, m.Halts w true (initial k y) n → ∃ t ≤ q.val (w.length+n), ∀ z,
        let c := u.run w z t
        u.accept c.state = true ∧ c.head = 0 ∧ c.tape = (u.initial y).tape := by
  refine ⟨_,_,machine m,clock,input_inj m,input_ne m,det m hd,absorbing m,?_⟩
  intro w y n h
  obtain ⟨z,t,s,time,finish,ok⟩ := realize m h
  refine ⟨t,time,?_⟩
  intro u
  rw [deterministic m hd w u z,finish,initial_eq]
  exact ⟨(accept_ready m _ _).mpr ok,rfl,rfl⟩

#print axioms recognizes
#print axioms writes
end TreeTime.Stack.Machine
