import StackPrims
import StackTools
import StackTotalCore
import TapeBridge

/-!
Select a subsequence of a serialized tree list. Each iteration chooses
one of two deterministic scans for the next tree. A retained tree and
its leading list constructor are written to the reverse buffer. There
is no copy of the remaining suffix. The final transfer restores order.
-/
namespace TreeTime.Stack

open TapeBridge (select)

private def itemCmd (keep : Bool) : Cmd :=
  .pop 0 ;; (if keep then .push 2 true else .skip) ;; gatherCmd keep

private def filterLoop : Cmd := .loop 0 (some false) (.choice (itemCmd true) (itemCmd false))
private def finishFilter : Cmd := .pop 0 ;; .push 2 false ;; transfer 2 0

def filterCmd : Cmd := filterLoop ;; finishFilter

private def block (a : D) (acc : Bits) := a.bits.reverse ++ (true :: acc)

private def blocks : List D → Bits
  | [] => []
  | a :: l => blocks l ++ block a []

private theorem blocks_cons (a : D) (l : List D) (acc : Bits) :
    blocks (a :: l) ++ acc = blocks l ++ block a acc := by
  simp [blocks,block]

private theorem blocks_reverse (l : List D) :
    (D.list l).bits.reverse = false :: blocks l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [D.bits,blocks,block,ih]

private def input (l : List D) (acc : Bits) (s : Store) :=
  (D.list l).bits ::: [] ::: acc ::: s

private def output (l : List D) (acc : Bits) (s : Store) :=
  [false] ::: [] ::: (blocks l ++ acc) ::: s

private theorem item_det (keep : Bool) : (itemCmd keep).Det := by
  cases keep <;> simp [itemCmd,Cmd.Det,gatherCmd_det]

private theorem item_run (keep : Bool) (a : D) (l : List D) (acc : Bits) (s : Store) :
    Run (itemCmd keep) (input (a :: l) acc s)
      (input l (if keep then block a acc else acc) s) (5 * a.size + 4) := by
  have pop : Run (.pop 0) (input (a :: l) acc s)
      ((a.bits ++ (D.list l).bits) ::: [] ::: acc ::: s) 1 := by
    simpa [input,D.bits] using Run.pop 0 (input (a :: l) acc s)
  cases keep
  · exact (pop.seq ((Run.skip _).seq (gatherCmd_run false a _ acc s))).mono (by omega)
  · have push : Run (.push 2 true) ((a.bits ++ (D.list l).bits) ::: [] ::: acc ::: s)
        ((a.bits ++ (D.list l).bits) ::: [] ::: (true :: acc) ::: s) 1 := by
      simpa using Run.push 2 true ((a.bits ++ (D.list l).bits) ::: [] ::: acc ::: s)
    exact (pop.seq (push.seq (gatherCmd_run true a _ (true :: acc) s))).mono (by omega)

private theorem loop_run (l : List D) (z : Nat → Bool) (acc : Bits) (s : Store) :
    Run filterLoop (input l acc s) (output (select l z) acc s) (6 * (D.list l).size + 1) := by
  induction l generalizing z acc with
  | nil =>
    refine Run.mono (.done rfl) ?_
    decide
  | cons a l ih =>
    cases h : z 0
    · simp only [select,h,Bool.false_eq_true,↓reduceIte]
      refine Run.mono (.more (by simp [input,D.bits]) (.right (item_run false a l acc s))
        (ih (fun t => z (t + 1)) acc)) ?_
      simp only [D.list,D.size]
      omega
    · simp only [select,h,↓reduceIte,output,blocks_cons]
      refine Run.mono (.more (by simp [input,D.bits]) (.left (item_run true a l acc s))
        (ih (fun t => z (t + 1)) (block a acc))) ?_
      simp only [D.list,D.size]
      omega

private theorem finish_det : finishFilter.Det := by
  simp [finishFilter,Cmd.Det,transfer_det]

private theorem finish_run (l : List D) (s : Store) :
    Run finishFilter (output l [] s) ((D.list l).bits ::: [] ::: [] ::: s)
      (4 * (D.list l).size + 3) := by
  have pop := Run.pop 0 (output l [] s)
  have push := Run.push 2 false ([] ::: [] ::: blocks l ::: s)
  have reset := transfer_run 2 0 (by decide) ([] ::: [] ::: (D.list l).bits.reverse ::: s)
  simp [output] at pop push reset
  rw [← blocks_reverse] at push
  simp only [output,List.append_nil]
  refine Run.mono (pop.seq (push.seq reset)) ?_
  omega

theorem filterCmd_run_linear (l : List D) (z : Nat → Bool) :
    Run filterCmd ((D.list l).bits ::: empty) ((D.list (select l z)).bits ::: empty)
      (10 * (D.list l).size + 4) := by
  have size := TapeBridge.select_size l z
  have r := (loop_run l z [] empty).seq (finish_run (select l z) empty)
  simpa only [filterCmd,input,cons_empty] using r.mono
    (show _ ≤ 10 * (D.list l).size + 4 from by omega)

theorem filterCmd_run (l : List D) (z : Nat → Bool) :
    Run filterCmd ((D.list l).bits ::: empty) ((D.list (select l z)).bits ::: empty)
      (1000 * ((D.list l).size + 1)^2) := by
  refine (filterCmd_run_linear l z).mono ?_
  rw [Nat.pow_two,Nat.mul_add,Nat.mul_one]
  omega

private def choose (b : Bool) (z : Nat → Bool) : Nat → Bool
  | 0 => b
  | n+1 => z n

private theorem loop_sound {l : List D} {acc : Bits} {s t : Store} {n : Nat}
    (h : Exec filterLoop (input l acc s) t n) :
    ∃ z, t = output (select l z) acc s := by
  induction l generalizing acc n with
  | nil =>
    cases h with
    | done => exact ⟨fun _ => false,rfl⟩
    | more bad => exact (bad rfl).elim
  | cons a l ih =>
    cases h with
    | done bad => simp [input,D.bits] at bad
    | more _ step rest =>
      cases step with
      | left run =>
        rw [← (item_run true a l acc s).unique (item_det true) run] at rest
        obtain ⟨z,ok⟩ := ih rest
        refine ⟨choose true z,?_⟩
        simpa [choose,select,output,blocks_cons] using ok
      | right run =>
        rw [← (item_run false a l acc s).unique (item_det false) run] at rest
        obtain ⟨z,ok⟩ := ih rest
        refine ⟨choose false z,?_⟩
        simpa [choose,select] using ok

private theorem filter_sound {l : List D} {s t : Store} {n : Nat}
    (h : Exec filterCmd (input l [] s) t n) :
    ∃ z, t = ((D.list (select l z)).bits ::: [] ::: [] ::: s) := by
  cases h with
  | seq scan finish =>
    obtain ⟨z,rfl⟩ := loop_sound scan
    exact ⟨z,((finish_run _ _).unique finish_det finish).symm⟩

theorem filterCmd_sound {l : List D} {t : Store} {n : Nat}
    (h : Exec filterCmd ((D.list l).bits ::: empty) t n) :
    ∃ z, t = ((D.list (select l z)).bits ::: empty) := by
  have raw : Exec filterCmd (input l [] empty) t n := by simpa [input] using h
  simpa only [cons_empty] using filter_sound raw

private theorem loop_safe (l : List D) (acc : Bits) (s : Store) :
    Safe filterLoop (input l acc s) (fun t => ∃ z, t = output (select l z) acc s)
      (6 * (D.list l).size + 1) := by
  induction l generalizing acc with
  | nil =>
    refine Safe.weaken (P := fun t => ∃ z, t = output (select [] z) acc s)
      (.done rfl ⟨fun _ => false,rfl⟩) (by decide) (fun _ h => h)
  | cons a l ih =>
    let next (b : Bool) := if b then block a acc else acc
    let mid (t : Store) := ∃ b, t = input l (next b) s
    have step (b : Bool) : Safe (itemCmd b) (input (a :: l) acc s) mid (5 * a.size + 4) :=
      .det (item_det b) (item_run b a l acc s) ⟨b,rfl⟩
    let post := fun t => ∃ z, t = output (select (a :: l) z) acc s
    have rest : ∀ t, mid t → Safe filterLoop t post (6 * (D.list l).size + 1) := by
      rintro _ ⟨b,rfl⟩
      refine (ih (next b)).weaken (Nat.le_refl _) ?_
      rintro _ ⟨z,rfl⟩
      refine ⟨choose b z,?_⟩
      cases b <;> simp [next,select,choose,output,blocks_cons]
    refine Safe.weaken (Safe.more (by simp [input,D.bits])
      (.choice (step true) (step false)) rest) ?_ (fun _ h => h)
    simp only [D.list,D.size]
    omega

/-- All branches terminate within the same linear bound, even the ones
that discard the whole list. -/
theorem filterCmd_safe (l : List D) :
    Safe filterCmd ((D.list l).bits ::: empty)
      (fun t => ∃ z, t = ((D.list (select l z)).bits ::: empty)) (10 * (D.list l).size + 4) := by
  have scan := loop_safe l [] empty
  simp only [input,cons_empty] at scan
  rw [show 10 * (D.list l).size + 4 = 6 * (D.list l).size + 1 +
    (4 * (D.list l).size + 3) by omega]
  refine .seq scan ?_
  rintro _ ⟨z,rfl⟩
  have finish := finish_run (select l z) empty
  simp only [cons_empty] at finish
  have bound := TapeBridge.select_size l z
  exact .det finish_det (finish.mono (by omega)) ⟨z,rfl⟩

#print axioms filterCmd_safe
#print axioms filterCmd_run_linear
#print axioms filterCmd_run
#print axioms filterCmd_sound

end TreeTime.Stack
