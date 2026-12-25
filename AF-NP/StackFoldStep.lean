import StackCopy
import StackPrims

/-! A fold stores the original argument, cap, state and unprocessed list
in consecutive registers. At loop boundaries the other stacks are empty. -/
namespace TreeTime.Stack.Folding

private def flipOuter := transfer 0 3 ;; transfer 2 4 ;; transfer 3 2 ;; transfer 4 0

private theorem flip_det : flipOuter.Det := by simp [flipOuter,Cmd.Det,transfer_det]

private theorem flip_run (a b c : Bits) :
    Run flipOuter (a ::: b ::: c ::: empty) (c ::: b ::: a ::: empty)
      (8*(a.length+c.length)+4) := by
  have p := transfer_run 0 3 (by decide) (a ::: b ::: c ::: [] ::: empty)
  have q := transfer_run 2 4 (by decide) ([] ::: b ::: c ::: a.reverse ::: [] ::: empty)
  have r := transfer_run 3 2 (by decide) ([] ::: b ::: [] ::: a.reverse ::: c.reverse ::: empty)
  have u := transfer_run 4 0 (by decide) ([] ::: b ::: a ::: [] ::: c.reverse ::: empty)
  simp only [cons_zero,cons_succ,put_succ,put_zero] at p q r u
  simp at p q r u
  exact (p.seq (q.seq (r.seq u))).mono (by omega)

private def extract := Cmd.pop 1 ;; splitCmd.shift ;; flipOuter ;; join.shift

private theorem extract_det : extract.Det :=
  ⟨trivial,splitCmd_det.shift,flip_det,join_det.shift⟩

private theorem extract_run (s i r : D) :
    Run extract (s.bits ::: (D.pair i r).bits ::: empty)
      (r.bits ::: (D.pair i s).bits ::: empty) (100*(s.size+i.size+r.size+1)) := by
  have drop := Run.pop 1 (s.bits ::: (D.pair i r).bits ::: empty)
  simp [D.bits] at drop
  have read := (splitCmd_run i r.bits empty).shift s.bits
  have flip := flip_run s.bits i.bits r.bits
  simp only [cons_empty,D.bits_length] at read flip
  exact (drop.seq (read.seq (flip.seq ((join_run i s).shift r.bits)))).mono (by omega)

private def front := clone 0 4 5 6 ;; (swap ;; join).shift.shift.shift

private theorem front_det : front.Det :=
  ⟨clone_det ..,Cmd.Det.shift (Cmd.Det.shift (Cmd.Det.shift ⟨swap_det,join_det⟩))⟩

private theorem front_run (x c r y : D) :
    Run front (x.bits ::: c.bits ::: r.bits ::: y.bits ::: empty)
      (x.bits ::: c.bits ::: r.bits ::: (D.pair x y).bits ::: empty)
      (60*(x.size+y.size+1)) := by
  have a := clone_run 0 4 5 6 (x.bits ::: c.bits ::: r.bits ::: y.bits ::: [] ::: empty)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  simp only [cons_zero,put_succ,put_zero] at a
  have b := swap_run y.bits x.bits empty
  simp only [cons_empty,D.bits_length] at a b
  exact (a.seq ((((b.seq (join_run x y)).shift r.bits).shift c.bits).shift x.bits)).mono (by omega)

private def testSize := clone 2 3 4 5 ;; clone 0 4 5 6 ;; leCmd.shift.shift.shift

private theorem test_det : testSize.Det :=
  ⟨clone_det ..,clone_det ..,leCmd_det.shift.shift.shift⟩

private theorem test_run (c r y : D) :
    Run testSize (c.bits ::: r.bits ::: y.bits ::: empty)
      (c.bits ::: r.bits ::: y.bits ::: (D.bit (decide (y.size ≤ c.size))).bits ::: empty)
      (32*(y.size+c.size+1)) := by
  have a := clone_run 2 3 4 5 (c.bits ::: r.bits ::: y.bits ::: [] ::: empty)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have b := clone_run 0 4 5 6 (c.bits ::: r.bits ::: y.bits ::: y.bits ::: [] ::: empty)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  simp only [cons_zero,cons_succ,put_succ,put_zero] at a b
  have e := leCmd_run y.bits c.bits empty
  simp only [cons_empty,D.bits_length] at a b e
  exact (a.seq (b.seq (((e.shift y.bits).shift r.bits).shift c.bits))).mono (by omega)

private def choose : Cmd :=
  .cond 1 (some true) clear.shift (clear.shift ;; clear ;; .push 0 false)

private theorem choose_det : choose.Det :=
  ⟨clear_det.shift,clear_det.shift,clear_det,trivial⟩

private theorem choose_run (c y : D) :
    Run choose (y.bits ::: (D.bit (decide (y.size ≤ c.size))).bits ::: empty)
      ((D.clip c y).bits ::: empty) (2*y.size+10) := by
  by_cases le : y.size ≤ c.size
  · rw [D.clip_eq le,decide_eq_true le]
    have h := (clear_run (D.bit true).bits empty).shift y.bits
    rw [cons_empty] at h
    exact (Run.yes (i := 1) (o := some true) (d := clear.shift ;; clear ;; .push 0 false)
      rfl h).mono (by simp [D.bit])
  · rw [D.clip,ite_eq_right le,decide_eq_false le]
    have h := (clear_run (D.bit false).bits empty).shift y.bits
    have e := clear_run y.bits empty
    have b : Run (.push 0 false) empty (D.nil.bits ::: empty) 1 := by
      have r := Run.push 0 false ([] ::: empty)
      rw [cons_zero,put_zero,cons_empty] at r
      exact r
    simp only [cons_empty,D.bits_length] at h e
    exact (Run.no (i := 1) (o := some true) (c := clear.shift)
      (by simp [D.bit,D.bits]) (h.seq (e.seq b))).mono (by simp [D.bit]; omega)

private def finish := testSize ;; choose.shift.shift ;; swap.shift

private theorem finish_det : finish.Det :=
  ⟨test_det,choose_det.shift.shift,swap_det.shift⟩

private theorem finish_run (c r y : D) :
    Run finish (c.bits ::: r.bits ::: y.bits ::: empty)
      (c.bits ::: (D.clip c y).bits ::: r.bits ::: empty)
      (60*(c.size+r.size+y.size+1)) := by
  have a := test_run c r y
  have b := ((choose_run c y).shift r.bits).shift c.bits
  have d := (swap_run r.bits (D.clip c y).bits empty).shift c.bits
  simp only [cons_empty,D.bits_length] at d
  exact (a.seq (b.seq d)).mono (by have := D.clip_le c y; omega)

def step (p : Cmd) := extract.shift.shift ;; front ;; p.shift.shift.shift ;; finish.shift

theorem step_det {p : Cmd} (h : p.Det) : (step p).Det :=
  ⟨extract_det.shift.shift,front_det,h.shift.shift.shift,finish_det.shift⟩

def frame (x c s r : D) := x.bits ::: c.bits ::: s.bits ::: r.bits ::: empty

theorem step_run (x c s i r y : D) {n : Nat} {p : Cmd}
    (h : Run p ((D.pair x (D.pair i s)).bits ::: empty) (y.bits ::: empty) n) :
    Run (step p) (frame x c s (D.pair i r)) (frame x c (D.clip c y) r)
      (200*(x.size+c.size+s.size+i.size+r.size+y.size+2)+n) := by
  have a := ((extract_run s i r).shift c.bits).shift x.bits
  have b := front_run x c r (.pair i s)
  have f := (finish_run c r y).shift x.bits
  exact (a.seq (b.seq ((((h.shift r.bits).shift c.bits).shift x.bits).seq f))).mono
    (by simp only [D.size]; omega)

#print axioms step_run
end TreeTime.Stack.Folding
