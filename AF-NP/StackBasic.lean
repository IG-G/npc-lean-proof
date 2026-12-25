import StackRun
namespace TreeTime.Stack

def clear : Cmd := .loop 0 none (.pop 0)
theorem clear_det : clear.Det := trivial

theorem clear_run (a : Bits) (s : Store) : Run clear (a ::: s) ([] ::: s) (2*a.length+1) := by
  induction a with
  | nil => exact .done rfl
  | cons i l ih =>
    have step : Run (.pop 0) ((i :: l) ::: s) (l ::: s) 1 := by
      simpa using Run.pop 0 ((i :: l) ::: s)
    exact (Run.more (by simp) step ih).mono (by simp; omega)

def transfer (i j : Nat) : Cmd :=
  .loop i none (.seq (.cond i (some true) (.push j true) (.push j false)) (.pop i))

theorem transfer_det (i j : Nat) : (transfer i j).Det := by simp [transfer,Cmd.Det]

private theorem transfer_step (s : Store) (i j : Nat) (ne : i ≠ j) (b : Bool) (x : Bits)
    (h : s i = b :: x) :
    Run (.seq (.cond i (some true) (.push j true) (.push j false)) (.pop i)) s
      (put (put s j (b :: s j)) i x) 3 := by
  have move : Run (.cond i (some true) (.push j true) (.push j false))
      s (put s j (b :: s j)) 2 := by
    cases b
    · exact .no (by simp [h]) (.push _ _ _)
    · exact .yes (by simp [h]) (.push _ _ _)
  have tail : (put s j (b :: s j) i).tail = x := by simp [put,ne,h]
  have drop := Run.pop i (put s j (b :: s j))
  rw [tail] at drop
  exact move.seq drop

private theorem transfer_aux (i j : Nat) (ne : i ≠ j) (x : Bits) (s : Store) (h : s i = x) :
    Run (transfer i j) s (put (put s i []) j (x.reverse ++ s j)) (4*x.length+1) := by
  induction x generalizing s with
  | nil =>
    have eq : put (put s i []) j ([].reverse ++ s j) = s := by
      funext k
      by_cases a : k = j
      · simp [put,a]
      by_cases b : k = i
      · subst k; simp [put,ne,h]
      simp [put,a,b]
    rw [eq]
    exact .done (by simp [h])
  | cons b x ih =>
    let t := put (put s j (b :: s j)) i x
    have r := ih t (by simp [t,put])
    have eq : put (put t i []) j (x.reverse ++ t j) =
        put (put s i []) j ((b :: x).reverse ++ s j) := by
      funext k
      by_cases a : k = j
      · simp [put,t,a,Ne.symm ne]
      simp [t,put,a]
      split <;> rfl
    rw [eq] at r
    exact (Run.more (by simp [h]) (transfer_step s i j ne b x h) r).mono (by simp; omega)

theorem transfer_run (i j : Nat) (ne : i ≠ j) (s : Store) :
    Run (transfer i j) s (put (put s i []) j ((s i).reverse ++ s j)) (4*(s i).length+1) :=
  transfer_aux i j ne (s i) s rfl

def back := transfer 1 0
theorem back_det : back.Det := transfer_det _ _
theorem back_run (a b : Bits) (s : Store) :
    Run back (a ::: b ::: s) ((b.reverse ++ a) ::: [] ::: s) (4*b.length+1) := by
  simpa [back] using transfer_run 1 0 (by decide) (a ::: b ::: s)

def swap := transfer 0 2 ;; transfer 1 3 ;; transfer 2 1 ;; transfer 3 0
theorem swap_det : swap.Det := by simp [swap,Cmd.Det,transfer_det]
theorem swap_run (a b : Bits) (s : Store) :
    Run swap (a ::: b ::: [] ::: [] ::: s) (b ::: a ::: [] ::: [] ::: s)
      (20*(a.length+b.length)+10) := by
  have h := transfer_run 0 2 (by decide) (a ::: b ::: [] ::: [] ::: s)
  have i := transfer_run 1 3 (by decide) ([] ::: b ::: a.reverse ::: [] ::: s)
  have j := transfer_run 2 1 (by decide) ([] ::: [] ::: a.reverse ::: b.reverse ::: s)
  have k := transfer_run 3 0 (by decide) ([] ::: a ::: [] ::: b.reverse ::: s)
  simp at h i j k
  exact (h.seq (i.seq (j.seq k))).mono (by omega)

end TreeTime.Stack
