import StackControlRun

/-! Any terminating path from an entry must first execute that entire
command. The proof extracts its source evaluation and the residual path
starting at its continuation. This also handles nondeterministic loops. -/
namespace TreeTime.Stack.Control

variable {k : Nat} {S : Type} {m : Machine k S}
  {q : S} {x y : Bank k} {n : Nat} {a : Code k}

theorem Place.consume (p : Place a m) (done : m.stop q ≠ none)
    (steps : m.Steps p.entry x q y n) :
    ∃ (bit : Bool) (r : Nat), n = r+1 ∧
      m.Steps (m.step p.entry (tops x) bit).1
        ((m.step p.entry (tops x) bit).2.apply x) q y r := by
  cases steps with
  | refl => exact False.elim (done (p.active _))
  | @cons _ _ _ _ n b _ tail => exact ⟨b,n,rfl,tail⟩

/-- Extract the cost of the source execution as well as that of the
remaining machine transitions. No well-formedness of the continuation
is required. -/
theorem backward (c : Cmd) (s : Store) (done : m.stop q ≠ none) :
    bound c ≤ k → ∀ p : Place (build k c) m, m.Steps p.entry (project k s) q y n →
      ∃ (t : Store) (j r : Nat), Exec c s t j ∧
        m.Steps p.exit (project k t) q y r ∧ n = j+r := by
  induction c generalizing s n <;> simp only [build,bound,Nat.max_le]
  case skip =>
    intro _ p h
    obtain ⟨b,r,h,e⟩ := p.consume done h
    rw [p.issue_step] at e
    exact ⟨s,1,r,.skip _,e,by omega⟩
  case push i b =>
    intro le p h
    obtain ⟨z,r,h,e⟩ := p.consume done h
    rw [p.issue_step] at e
    simp only [pushed le] at e
    exact ⟨_,1,r,.push i b s,e,by omega⟩
  case pop i =>
    intro le p h
    obtain ⟨z,r,h,e⟩ := p.consume done h
    rw [p.issue_step] at e
    simp only [popped le] at e
    exact ⟨_,1,r,.pop i s,e,by omega⟩
  case seq a b ha hb =>
    intro le p h
    obtain ⟨u,i,o,l,t1,e1⟩ := ha s le.1 p.left h
    obtain ⟨v,j,r,g,t2,e2⟩ := hb u le.2 p.right t1
    exact ⟨v,i+j,r,.seq l g,t2,by omega⟩
  case cond i o a b ha hb =>
    intro le p h
    obtain ⟨z,j,h,e⟩ := p.consume done h
    rw [p.branch_step] at e
    simp only [read le.1,Op.apply,decide_eq_true_eq] at e
    by_cases eq : (s i).head? = o
    · rw [ite_eq_left eq] at e
      obtain ⟨u,l,r,exec,tail,cost⟩ := ha s le.2.1 p.yes e
      exact ⟨u,l+1,r,.yes eq exec,tail,by omega⟩
    · rw [ite_eq_right eq] at e
      obtain ⟨u,l,r,exec,tail,cost⟩ := hb s le.2.2 p.no e
      exact ⟨u,l+1,r,.no eq exec,tail,by omega⟩
  case choice a b ha hb =>
    intro le p h
    obtain ⟨z,j,h,e⟩ := p.consume done h
    rw [p.branch_step] at e
    cases z with
    | true =>
      obtain ⟨u,l,r,exec,tail,cost⟩ := ha s le.1 p.yes e
      exact ⟨u,l+1,r,.left exec,tail,by omega⟩
    | false =>
      obtain ⟨u,l,r,exec,tail,cost⟩ := hb s le.2 p.no e
      exact ⟨u,l+1,r,.right exec,tail,by omega⟩
  case loop i o a ha =>
    induction n using Nat.strongRecOn generalizing s with
    | ind n ih =>
      intro le p h
      obtain ⟨z,j,h,e⟩ := p.consume done h
      rw [p.loop_step] at e
      simp only [read le.1,Op.apply,decide_eq_true_eq] at e
      by_cases eq : (s i).head? = o
      · rw [ite_eq_left eq] at e
        exact ⟨s,1,j,.done eq,e,by omega⟩
      · rw [ite_eq_right eq] at e
        obtain ⟨u,l,r,exec,tail,cost⟩ := ha s le.2 p.body e
        obtain ⟨v,f,g,next,last,t⟩ := ih r (by omega) u le p tail
        exact ⟨v,l+f+1,g,.more eq exec next,last,by omega⟩

#print axioms backward
end TreeTime.Stack.Control
