import StackBasic
namespace TreeTime.Stack

@[simp] theorem cons_empty : ([] ::: empty) = empty := by
  funext i; cases i <;> rfl

theorem Exec.unique {c : Cmd} {s t u : Store} {n m : Nat}
    (h : Exec c s t n) (det : c.Det) (g : Exec c s u m) : t = u := by
  induction h generalizing u m with
  | skip | push | pop => cases g; rfl
  | seq _ _ ih jh =>
    cases g with
    | seq a b =>
      cases ih det.1 a
      exact jh det.2 b
  | yes e _ ih =>
    cases g with
    | yes _ r => exact ih det.1 r
    | no a => exact (a e).elim
  | no e _ ih =>
    cases g with
    | no _ r => exact ih det.2 r
    | yes a => exact (e a).elim
  | done e =>
    cases g with
    | done => rfl
    | more a => exact (a e).elim
  | more e _ _ ih jh =>
    cases g with
    | done a => exact (e a).elim
    | more _ a b =>
      cases ih det a
      exact jh det b
  | left | right => exact False.elim det

theorem Run.unique {c : Cmd} {s t u : Store} {n m : Nat}
    (h : Run c s t n) (det : c.Det) (g : Exec c s u m) : t = u := by
  obtain ⟨_,r,_⟩ := h
  exact r.unique det g

def move := transfer 0 2 ;; transfer 2 1
def up := transfer 1 2 ;; transfer 2 0
theorem move_det : move.Det := ⟨transfer_det ..,transfer_det ..⟩
theorem up_det : up.Det := ⟨transfer_det ..,transfer_det ..⟩

theorem move_run (a b : Bits) (s : Store) :
    Run move (a ::: b ::: [] ::: s) ([] ::: (a ++ b) ::: [] ::: s) (8*a.length+2) := by
  have h := transfer_run 0 2 (by decide) (a ::: b ::: [] ::: s)
  have i := transfer_run 2 1 (by decide) ([] ::: b ::: a.reverse ::: s)
  simp at h i
  exact (h.seq i).mono (by omega)

theorem up_run (a b : Bits) (s : Store) :
    Run up (a ::: b ::: [] ::: s) ((b ++ a) ::: [] ::: [] ::: s) (8*b.length+2) := by
  have h := transfer_run 1 2 (by decide) (a ::: b ::: [] ::: s)
  have i := transfer_run 2 0 (by decide) (a ::: [] ::: b.reverse ::: s)
  simp at h i
  exact (h.seq i).mono (by omega)

end TreeTime.Stack
