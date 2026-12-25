import StackTotalCore
import StackControlCompile

/-!
Preservation of total correctness by the finite-control compiler. A
continuation has its own budget. Every choice in the embedded command
must reach a continuation satisfying that budget, even when the enclosing
machine is nondeterministic.
-/
namespace TreeTime.Stack
variable {k : Nat} {S : Type} {m : Machine k S}

theorem Machine.Total.mono {s : S} {x : Bank k} {i j : Nat}
    (h : m.Total s x i) (le : i ≤ j) : m.Total s x j := by
  induction i generalizing s x j with
  | zero =>
    cases j with
    | zero => exact h
    | succ j =>
      simp only [Machine.Total] at h ⊢
      intro go
      exact False.elim (h go)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [Machine.Total] at h ⊢
      exact fun go b => ih (h go b) (Nat.le_of_succ_le_succ le)

namespace Control
namespace Place
variable {a b : Code k} {op : Op k} {c : Tops k → Bool → Bool} {d : Tops k → Bool}
  {x : Bank k} {r : Nat}

theorem total_issue (p : Place (Code.issue op) m)
    (tail : m.Total p.exit (op.apply x) r) : m.Total p.entry x (r+1) := by
  rw [Machine.Total]
  intro _ z
  simpa only [Machine.next,p.issue_step] using tail

theorem total_branch (p : Place (a.branch b c) m)
    (tail : ∀ z, m.Total (if c (tops x) z then p.yes.entry else p.no.entry) x r) :
    m.Total p.entry x (r+1) := by
  rw [Machine.Total]
  intro _ z
  simpa only [Machine.next,p.branch_step,Op.apply] using tail z

theorem total_loop (p : Place (a.loop d) m)
    (tail : m.Total (if d (tops x) then p.exit else p.body.entry) x r) :
    m.Total p.entry x (r+1) := by
  rw [Machine.Total]
  intro _ z
  simpa only [Machine.next,p.loop_step,Op.apply] using tail

end Place

/-- A deterministic fragment has the same behavior on every branch,
even if the continuation reads choice bits. -/
theorem total_det {c : Cmd} {s t : Store} {n : Nat} (h : Exec c s t n) :
    c.Det → bound c ≤ k → ∀ (p : Place (build k c) m) (r : Nat),
      m.Total p.exit (project k t) r → m.Total p.entry (project k s) (n+r) := by
  induction h <;> simp only [bound,Nat.max_le,build,Cmd.Det] <;> intro det le p r tail
  case skip =>
    rw [Nat.one_add]
    exact p.total_issue tail
  case push i b s =>
    rw [Nat.one_add]
    apply p.total_issue
    rw [pushed le]
    exact tail
  case pop i s =>
    rw [Nat.one_add]
    apply p.total_issue
    rw [popped le]
    exact tail
  case seq _ _ h1 h2 =>
    rw [Nat.add_assoc]
    exact h1 det.1 le.1 p.left _ (h2 det.2 le.2 p.right _ tail)
  case yes eq _ ih =>
    rw [Nat.succ_add]
    apply p.total_branch
    intro z
    rw [read le.1,ite_eq_left (decide_eq_true eq)]
    exact ih det.1 le.2.1 p.yes _ tail
  case no ne _ ih =>
    rw [Nat.succ_add]
    apply p.total_branch
    intro z
    rw [read le.1,ite_eq_right (fun k => ne (of_decide_eq_true k))]
    exact ih det.2 le.2.2 p.no _ tail
  case done eq =>
    rw [Nat.one_add]
    apply p.total_loop
    rw [read le.1,ite_eq_left (decide_eq_true eq)]
    exact tail
  case more ne _ _ h1 h2 =>
    rw [Nat.succ_add,Nat.add_assoc]
    apply p.total_loop
    rw [read le.1,ite_eq_right (fun k => ne (of_decide_eq_true k))]
    exact h1 det le.2 p.body _ (h2 det (Nat.max_le.mpr le) p _ tail)
  case left => contradiction
  case right => contradiction

theorem total_at {c : Cmd} {s : Store} {n : Nat} {P : Store → Prop} (h : Safe c s P n) :
    bound c ≤ k → ∀ (p : Place (build k c) m) (r : Nat),
      (∀ t, P t → m.Total p.exit (project k t) r) → m.Total p.entry (project k s) (n+r) := by
  induction h <;> try simp only [bound,Nat.max_le,build]
  all_goals intro le p r tail
  case det d run post =>
    obtain ⟨j,exec,hj⟩ := run
    exact (total_det exec d le p r (tail _ post)).mono (Nat.add_le_add_right hj r)
  case seq _ _ h1 h2 =>
    rw [Nat.add_assoc]
    exact h1 le.1 p.left _ (fun t ht => h2 t ht le.2 p.right _ tail)
  case choice _ _ h1 h2 =>
    rw [Nat.succ_add]
    apply p.total_branch
    intro z
    cases z
    · exact h2 le.2 p.no _ tail
    · exact h1 le.1 p.yes _ tail
  case done eq post =>
    rw [Nat.one_add]
    apply p.total_loop
    rw [read le.1,ite_eq_left (decide_eq_true eq)]
    exact tail _ post
  case more ne _ _ h1 h2 =>
    rw [Nat.succ_add,Nat.add_assoc]
    apply p.total_loop
    rw [read le.1,ite_eq_right (fun k => ne (of_decide_eq_true k))]
    exact h1 le.2 p.body _ (fun t ht => h2 t ht (Nat.max_le.mpr le) p _ tail)
  case weaken _ hj imp ih =>
    exact (ih le p r (fun t ht => tail t (imp t ht))).mono (Nat.add_le_add_right hj r)

/-- The last transition reads the output and stops, for either answer. -/
theorem total {c : Cmd} {w : Bits} {n : Nat} {P : Store → Prop}
    (h : Safe c (w ::: empty) P n) :
    let m := (build (bound c) c).close false
    m.Total m.start (initial (bound c) w) (n+1) := by
  let a := build (bound c) c
  rw [init_bank]
  apply total_at h (Nat.le_refl _) (a.place false) 1
  intro t _
  rw [Machine.Total]
  intro _ _
  rw [Machine.Total]
  exact Option.some_ne_none _

#print axioms Machine.Total.mono
#print axioms total_det
#print axioms total_at
#print axioms total
end Control
end TreeTime.Stack
