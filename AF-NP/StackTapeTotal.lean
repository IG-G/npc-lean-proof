import StackTape
import StackTotalCore

/-!
Halting on every branch. A ready state is final for either stack answer,
including false. The tape choice stream is fixed throughout the induction,
and only the bit at the start of an instruction is supplied to the stacks.
-/
namespace TreeTime.StackTape
open Stack

variable {k : Nat} {S : Type} (m : Machine k S)

def halted (q : State k S) : Bool :=
  match q.2 with
  | .ready => (m.stop q.1).isSome
  | _ => false

theorem halted_accept (q : State k S) :
    (machine m).accept q = true → halted m q = true := by
  intro h
  rcases q with ⟨s,phase⟩
  cases phase <;> simp [machine,accept] at h
  simp [halted,h]

theorem halted_absorbs (q : State k S) (a : Cell k) (b : Bool)
    (h : halted m q = true) : (machine m).step q a b = ⟨q,a,.stay⟩ := by
  rcases q with ⟨s,phase⟩
  cases phase <;> simp [halted] at h
  cases eq : m.stop s with
  | none => simp [eq] at h
  | some _ => simp [machine,step,eq]

private theorem at_stop (s : S) (x : Bank k) (done : m.stop s ≠ none) :
    halted m (ready s x).state = true := by
  obtain ⟨b,eq⟩ := Option.ne_none_iff_exists'.mp done
  simp [ready,frame,halted,eq]

private theorem halts_from (w : Bits) (z : Nat → Bool) (s : S) (x : Bank k)
    (n : Nat) (h : m.Total s x n) (t : Nat)
    (start : (machine m).run w z t = ready s x)
    (bound : Nat) (le : ∀ i, (x i).length ≤ bound) :
    ∃ d ≤ n * (2*(bound+n)+3), halted m ((machine m).run w z (t+d)).state = true := by
  induction n generalizing s x t bound with
  | zero =>
    rw [Machine.Total] at h
    exact ⟨0,Nat.zero_le _,by rw [Nat.add_zero,start]; exact at_stop m s x h⟩
  | succ n ih =>
    by_cases go : m.stop s = none
    · have first := instruction m s x go w z t start
      rw [Machine.Total] at h
      obtain ⟨d,time,done⟩ := ih _ _ (h go (z t)) _ first (bound+1) (height m s x (z t) bound le)
      refine ⟨cost m s x (z t)+d,?_,by rw [← Nat.add_assoc]; exact done⟩
      have := cost_le m s x (z t) bound le
      rw [Nat.succ_mul,show bound+(n+1) = bound+1+n by omega]
      omega
    · exact ⟨0,Nat.zero_le _,by rw [Nat.add_zero,start]; exact at_stop m s x go⟩

theorem halts_all (w : Bits) (n : Nat) (h : m.Total m.start (initial k w) n)
    (z : Nat → Bool) :
    ∃ t ≤ clock.val (w.length+n), halted m ((machine m).run w z t).state = true := by
  have bound (i : Reg k) : ((initial k w) i).length ≤ w.length := by
    unfold initial
    split <;> simp
  obtain ⟨d,time,done⟩ := halts_from m w z _ _ n h 0 (initial_eq m w) w.length bound
  rw [Nat.zero_add] at done
  exact ⟨d,Nat.le_trans time (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)),done⟩

#print axioms halted_accept
#print axioms halted_absorbs
#print axioms halts_all
end TreeTime.StackTape
