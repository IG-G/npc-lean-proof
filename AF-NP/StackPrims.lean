import StackBasic
import BitWord

/-!
Straight-line tests and single-symbol loops for the primitives on bit
stacks. All bounds count transitions of the command language. The stack
suffix `s` is arbitrary and is preserved by each command.
-/
namespace TreeTime.Stack

private theorem putBit0 (b : Bool) (x : Bits) (s : Store) :
    Run (.push 0 b) (x ::: s) ((b :: x) ::: s) 1 := by
  simpa using Run.push 0 b (x ::: s)

private theorem putBit1 (b : Bool) (x y : Bits) (s : Store) :
    Run (.push 1 b) (x ::: y ::: s) (x ::: (b :: y) ::: s) 1 := by
  simpa using Run.push 1 b (x ::: y ::: s)

private theorem putBit2 (b : Bool) (x y z : Bits) (s : Store) :
    Run (.push 2 b) (x ::: y ::: z ::: s) (x ::: y ::: (b :: z) ::: s) 1 := by
  simpa using Run.push 2 b (x ::: y ::: z ::: s)

private theorem popBit0 (x : Bits) (s : Store) :
    Run (.pop 0) (x ::: s) (x.tail ::: s) 1 := by
  simpa using Run.pop 0 (x ::: s)

private theorem popBit1 (x y : Bits) (s : Store) :
    Run (.pop 1) (x ::: y ::: s) (x ::: y.tail ::: s) 1 := by
  simpa using Run.pop 1 (x ::: y ::: s)

/-- The second stack counts unfinished nodes. The third stores the
reversed prefix if requested. A fork adds one obligation and a leaf
removes one. -/
private def splitStep (keep : Bool) : Cmd :=
  .cond 0 (some true)
    (.pop 0 ;; .push 1 false ;; if keep then .push 2 true else .skip)
    (.pop 0 ;; .pop 1 ;; if keep then .push 2 false else .skip)

private def scanCmd (keep : Bool) : Cmd := .loop 1 none (splitStep keep)
def gatherCmd (keep : Bool) : Cmd := .push 1 false ;; scanCmd keep

def splitCmd : Cmd := gatherCmd true ;; back.shift ;; swap

theorem gatherCmd_det (keep : Bool) : (gatherCmd keep).Det := by
  cases keep <;> simp [gatherCmd,scanCmd,splitStep,Cmd.Det]

theorem splitCmd_det : splitCmd.Det := by
  simp [splitCmd,Cmd.Det,gatherCmd_det,back_det.shift,swap_det]

private theorem scanCmd_aux (keep : Bool) (a : D) (tail pending acc : Bits)
    (s t : Store) {n : Nat}
    (h : Run (scanCmd keep)
      (tail ::: pending ::: (if keep then a.bits.reverse ++ acc else acc) ::: s) t n) :
    Run (scanCmd keep) ((a.bits ++ tail) ::: (false :: pending) ::: acc ::: s) t
      (5 * a.size + n) := by
  induction a generalizing tail pending acc n with
  | nil =>
    cases keep
    · refine Run.mono (Run.more (by simp) (Run.no (by simp [D.bits])
        (.seq (popBit0 _ _) (.seq (popBit1 _ _ _) (.skip _)))) h) ?_
      simp
      omega
    · refine Run.mono (Run.more (by simp) (Run.no (by simp [D.bits])
        (.seq (popBit0 _ _) (.seq (popBit1 _ _ _) (putBit2 _ _ _ _ _)))) h) ?_
      simp
      omega
  | pair a b ha hb =>
    rw [D.bits,List.cons_append,List.append_assoc]
    simp only [D.bits,List.reverse_cons,List.reverse_append,List.append_assoc,
      List.singleton_append] at h
    cases keep
    · have rhs := hb tail pending acc h
      have lhs := ha (b.bits ++ tail) (false :: pending) acc rhs
      refine Run.mono (Run.more (by simp) (Run.yes rfl
        (.seq (popBit0 _ _) (.seq (putBit1 _ _ _ _) (.skip _)))) lhs) ?_
      simp
      omega
    · have rhs := hb tail pending (a.bits.reverse ++ true :: acc) h
      have lhs := ha (b.bits ++ tail) (false :: pending) (true :: acc) rhs
      refine Run.mono (Run.more (by simp) (Run.yes rfl
        (.seq (popBit0 _ _) (.seq (putBit1 _ _ _ _) (putBit2 _ _ _ _ _)))) lhs) ?_
      simp
      omega

theorem gatherCmd_run (keep : Bool) (a : D) (tail acc : Bits) (s : Store) :
    Run (gatherCmd keep) ((a.bits ++ tail) ::: [] ::: acc ::: s)
      (tail ::: [] ::: (if keep then a.bits.reverse ++ acc else acc) ::: s)
      (5 * a.size + 2) := by
  have scan := scanCmd_aux keep a tail [] acc s _ (Run.done rfl)
  exact ((putBit1 false _ _ _).seq scan).mono (by omega)

theorem splitCmd_run (a : D) (tail : Bits) (s : Store) :
    Run splitCmd ((a.bits ++ tail) ::: [] ::: [] ::: [] ::: s)
      (a.bits ::: tail ::: [] ::: [] ::: s) (64 * (a.size + tail.length) + 32) := by
  have scan := gatherCmd_run true a tail [] ([] ::: s)
  have reset := Run.shift tail (back_run [] a.bits.reverse ([] ::: s))
  simp only [↓reduceIte,List.append_nil,List.reverse_reverse,List.length_reverse] at scan reset
  refine Run.mono (.seq scan (.seq reset (swap_run tail a.bits s))) ?_
  simp only [D.bits_length]
  omega

/-- Both comparisons consume the second stack. If the first stack is
empty at the end, the result is true. On a mismatch equality leaves
an extra symbol on the first stack and empties the second. -/
private def finishCmp : Cmd :=
  .cond 0 none
    (.seq (.push 0 false) (.seq (.push 0 false) (.push 0 true)))
    (.seq clear (.push 0 false))

private def dropPair : Cmd := .seq (.pop 0) (.pop 1)
private def mismatch : Cmd := .seq clear.shift (.push 0 false)
private def testBit (b : Bool) : Cmd :=
  .cond 0 (some b) dropPair mismatch

private def eqLoop : Cmd := .loop 1 none (.cond 1 (some true) (testBit true) (testBit false))
private def leLoop : Cmd := .loop 1 none dropPair

def eqCmd : Cmd := .seq eqLoop finishCmp
def leCmd : Cmd := .seq leLoop finishCmp

theorem eqCmd_det : eqCmd.Det := by
  simp [eqCmd,eqLoop,testBit,dropPair,mismatch,finishCmp,Cmd.Det,clear_det,clear_det.shift]

theorem leCmd_det : leCmd.Det := by
  simp [leCmd,leLoop,dropPair,finishCmp,Cmd.Det,clear_det]

private theorem finishCmp_run (z : Bits) (s : Store) :
    Run finishCmp (z ::: s) ((D.bit (decide (z = []))).bits ::: s) (2 * z.length + 4) := by
  cases z with
  | nil =>
    refine Run.mono (.yes rfl (.seq (putBit0 _ _ _) (.seq (putBit0 _ _ _) (putBit0 _ _ _)))) ?_
    decide
  | cons b z =>
    refine Run.mono (.no (by simp) (.seq (clear_run _ _) (putBit0 _ _ _))) ?_
    omega

private theorem eqLoop_run (x y : Bits) (s : Store) :
    ∃ z : Bits, Run eqLoop (x ::: y ::: s) (z ::: [] ::: s) (8 * y.length + 1) ∧
      z.length ≤ x.length + 1 ∧ (z = [] ↔ x = y) := by
  induction y generalizing x with
  | nil => exact ⟨x, .done rfl, by omega, Iff.rfl⟩
  | cons b y ih =>
    by_cases h : x.head? = some b
    · obtain ⟨x,rfl⟩ : ∃ t, x = b :: t := by
        cases x with
        | nil => contradiction
        | cons a t => simp_all
      obtain ⟨z,run,len,ok⟩ := ih x
      refine ⟨z, ?_, by simp only [List.length_cons]; omega, by simpa using ok⟩
      cases b
      · refine Run.mono (.more (by simp) (.no (by simp)
          (.yes rfl (.seq (popBit0 _ _) (popBit1 _ _ _)))) run) ?_
        simp only [List.length_cons]
        omega
      · refine Run.mono (.more (by simp) (.yes rfl
          (.yes rfl (.seq (popBit0 _ _) (popBit1 _ _ _)))) run) ?_
        simp only [List.length_cons]
        omega
    · have ne : x ≠ b :: y := by rintro rfl; exact h rfl
      refine ⟨false :: x, ?_, by simp, by simp [ne]⟩
      have fail : Run (testBit b) (x ::: (b :: y) ::: s) ((false :: x) ::: [] ::: s)
          ((2 * (b :: y).length + 1 + 1) + 1) :=
        Run.mono (.no h (.seq (Run.shift x (clear_run _ _)) (putBit0 _ _ _))) (by omega)
      cases b
      · refine Run.mono (.more (by simp) (.no (by simp) fail) (.done rfl)) ?_
        simp only [List.length_cons]
        omega
      · refine Run.mono (.more (by simp) (.yes rfl fail) (.done rfl)) ?_
        simp only [List.length_cons]
        omega

private theorem leLoop_run (x y : Bits) (s : Store) :
    ∃ z : Bits, Run leLoop (x ::: y ::: s) (z ::: [] ::: s) (3 * y.length + 1) ∧
      z.length ≤ x.length ∧ (z = [] ↔ x.length ≤ y.length) := by
  induction y generalizing x with
  | nil => exact ⟨x, .done rfl, by omega, by simp⟩
  | cons b y ih =>
    obtain ⟨z,run,len,ok⟩ := ih x.tail
    refine ⟨z, ?_, by simp only [List.length_tail] at len; omega, ?_⟩
    · refine Run.mono (.more (by simp) (.seq (popBit0 _ _) (popBit1 _ _ _)) run) ?_
      simp only [List.length_cons]
      omega
    · rw [ok,List.length_tail,List.length_cons]
      omega

theorem eqCmd_run (x y : Bits) (s : Store) :
    Run eqCmd (x ::: y ::: s) ((D.bit (decide (x = y))).bits ::: [] ::: s)
      (16 * (x.length + y.length) + 16) := by
  obtain ⟨z,run,len,ok⟩ := eqLoop_run x y s
  have finish := finishCmp_run z ([] ::: s)
  simp only [ok] at finish
  exact (run.seq finish).mono (by omega)

theorem leCmd_run (x y : Bits) (s : Store) :
    Run leCmd (x ::: y ::: s) ((D.bit (decide (x.length ≤ y.length))).bits ::: [] ::: s)
      (16 * (x.length + y.length) + 16) := by
  obtain ⟨z,run,len,ok⟩ := leLoop_run x y s
  have finish := finishCmp_run z ([] ::: s)
  simp only [ok] at finish
  exact (run.seq finish).mono (by omega)

/-- Each block is written to a reverse buffer, then transferred back
to the input register with the trailing zero. -/
private def packStep : Cmd :=
  .cond 0 (some true)
    (.seq (.pop 0) (.seq (.push 1 true)
      (.seq (.push 1 true) (.seq (.push 1 false) (.push 1 false)))))
    (.seq (.pop 0) (.seq (.push 1 true) (.push 1 false)))

private def packLoop : Cmd := .loop 0 none packStep
def packCmd : Cmd := .seq packLoop (.seq (.push 1 false) back)

theorem packCmd_det : packCmd.Det := by
  simp [packCmd,packLoop,packStep,Cmd.Det,back_det]

private theorem packLoop_run (x acc : Bits) (s : Store) :
    ∃ z : Bits, (packWord x).reverse ++ acc = false :: z ∧
      Run packLoop (x ::: acc ::: s) ([] ::: z ::: s) (7 * x.length + 1) := by
  induction x generalizing acc with
  | nil => exact ⟨acc,rfl,.done rfl⟩
  | cons b x ih =>
    cases b
    · obtain ⟨z,eq,run⟩ := ih (false :: true :: acc)
      refine ⟨z,by simpa [packWord] using eq,?_⟩
      refine Run.mono (.more (by simp) (.no (by simp)
        (.seq (popBit0 _ _) (.seq (putBit1 _ _ _ _) (putBit1 _ _ _ _)))) run) ?_
      simp only [List.length_cons]
      omega
    · obtain ⟨z,eq,run⟩ := ih (false :: false :: true :: true :: acc)
      refine ⟨z,by simpa [packWord] using eq,?_⟩
      refine Run.mono (.more (by simp) (.yes rfl
        (.seq (popBit0 _ _) (.seq (putBit1 _ _ _ _) (.seq (putBit1 _ _ _ _)
          (.seq (putBit1 _ _ _ _) (putBit1 _ _ _ _)))))) run) ?_
      simp only [List.length_cons]
      omega

theorem packCmd_run (x : Bits) (s : Store) :
    Run packCmd (x ::: [] ::: s) (packWord x ::: [] ::: s) (32 * x.length + 16) := by
  obtain ⟨z,eq,run⟩ := packLoop_run x [] s
  rw [List.append_nil] at eq
  have reset := back_run [] (packWord x).reverse s
  rw [List.append_nil,List.reverse_reverse,List.length_reverse,eq] at reset
  have bound := packWord_length x
  exact (run.seq ((putBit1 false [] z s).seq reset)).mono (by omega)

/-- Read either 10 or 1100. A terminator or malformed block discards
the remainder, preserving just the completed output blocks. -/
private def expectBit (b : Bool) (next : Cmd) : Cmd :=
  .cond 0 (some b) (.seq (.pop 0) next) clear

private def unpackStep : Cmd :=
  expectBit true (.cond 0 (some false)
    (.seq (.pop 0) (.push 1 false))
    (expectBit true (expectBit false (expectBit false (.push 1 true)))))

private def unpackLoop : Cmd := .loop 0 none unpackStep
def unpackCmd : Cmd := .seq unpackLoop back

theorem unpackCmd_det : unpackCmd.Det := by
  simp [unpackCmd,unpackLoop,unpackStep,expectBit,Cmd.Det,back_det,clear_det]

private theorem expectYes {b : Bool} {next : Cmd} {x : Bits} {s t : Store} {n : Nat}
    (h : Run next (x ::: s) t n) :
    Run (expectBit b next) ((b :: x) ::: s) t (1 + n + 1) :=
  .yes rfl ((popBit0 (b :: x) s).seq h)

private theorem expectNo {b : Bool} {next : Cmd} {x : Bits} {s : Store}
    (h : x.head? ≠ some b) :
    Run (expectBit b next) (x ::: s) ([] ::: s) (2 * x.length + 1 + 1) :=
  .no h (clear_run _ _)

private theorem unpackLoop_run (x acc : Bits) (s : Store) :
    Run unpackLoop (x ::: acc ::: s) ([] ::: ((unpackWord x).reverse ++ acc) ::: s)
      (12 * x.length + 1) := by
  induction x using unpackWord.induct generalizing acc with
  | case1 w ih =>
    simp only [unpackWord,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine Run.mono (.more (by simp) (expectYes (.yes rfl
      (.seq (popBit0 _ _) (putBit1 _ _ _ _)))) (ih (false :: acc))) ?_
    simp only [List.length_cons]
    omega
  | case2 w ih =>
    simp only [unpackWord,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine Run.mono (.more (by simp) (expectYes (.no (by simp)
      (expectYes (expectYes (expectYes (putBit1 _ _ _ _)))))) (ih (true :: acc))) ?_
    simp only [List.length_cons]
    omega
  | case3 t h0 h1 =>
    rcases t with _ | ⟨_ | _, t⟩
    · exact .done rfl
    · refine Run.mono (.more (by simp) (expectNo (by simp)) (.done rfl)) ?_
      simp only [List.length_cons]
      omega
    rcases t with _ | ⟨_ | _, t⟩
    · refine Run.mono (.more (by simp)
        (expectYes (.no (by simp) (expectNo (by simp)))) (.done rfl)) ?_
      decide
    · exact (h0 t rfl).elim
    rcases t with _ | ⟨_ | _, t⟩
    · refine Run.mono (.more (by simp)
        (expectYes (.no (by simp) (expectYes (expectNo (by simp))))) (.done rfl)) ?_
      decide
    · rcases t with _ | ⟨_ | _, t⟩
      · refine Run.mono (.more (by simp) (expectYes (.no (by simp)
          (expectYes (expectYes (expectNo (by simp)))))) (.done rfl)) ?_
        decide
      · exact (h1 t rfl).elim
      · refine Run.mono (.more (by simp) (expectYes (.no (by simp)
          (expectYes (expectYes (expectNo (by simp)))))) (.done rfl)) ?_
        simp only [List.length_cons]
        omega
    · refine Run.mono (.more (by simp)
        (expectYes (.no (by simp) (expectYes (expectNo (by simp))))) (.done rfl)) ?_
      simp only [List.length_cons]
      omega

theorem unpackCmd_run (x : Bits) (s : Store) :
    Run unpackCmd (x ::: [] ::: s) (unpackWord x ::: [] ::: s) (32 * x.length + 16) := by
  have run := unpackLoop_run x [] s
  have reset := back_run [] (unpackWord x).reverse s
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at run reset
  have bound := unpackWord_length x
  exact (run.seq reset).mono (by omega)

#print axioms gatherCmd_det
#print axioms gatherCmd_run
#print axioms splitCmd_det
#print axioms splitCmd_run
#print axioms eqCmd_det
#print axioms eqCmd_run
#print axioms leCmd_det
#print axioms leCmd_run
#print axioms packCmd_det
#print axioms packCmd_run
#print axioms unpackCmd_det
#print axioms unpackCmd_run

end TreeTime.Stack
