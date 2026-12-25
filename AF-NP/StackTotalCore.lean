import StackRun
import TapeBridge

/-! A total-correctness judgment covering every possible choice.
The time bound is common to all outputs satisfying the postcondition. -/
namespace TreeTime.Stack

def Machine.Total {k : Nat} {S : Type} (m : Machine k S) (s : S) (x : Bank k) : Nat → Prop
  | 0 => m.stop s ≠ none
  | n+1 => m.stop s = none → ∀ b, m.Total (m.next s x b).1 (m.next s x b).2 n

inductive Safe : Cmd → Store → (Store → Prop) → Nat → Prop where
  | det {c : Cmd} {s t : Store} {n : Nat} {P : Store → Prop} (d : c.Det)
      (run : Run c s t n) (post : P t) : Safe c s P n
  | seq {a b s m n P Q} (first : Safe a s P m) (rest : ∀ t, P t → Safe b t Q n) :
      Safe (.seq a b) s Q (m+n)
  | choice {a b s n P} (left : Safe a s P n) (right : Safe b s P n) :
      Safe (.choice a b) s P (n+1)
  | done {i o a} {s : Store} {P : Store → Prop} (h : (s i).head? = o) (post : P s) :
      Safe (.loop i o a) s P 1
  | more {i o a} {s : Store} {m n P Q} (h : (s i).head? ≠ o)
      (body : Safe a s P m) (rest : ∀ t, P t → Safe (.loop i o a) t Q n) :
      Safe (.loop i o a) s Q (m+n+1)
  | weaken {a s P} {Q : Store → Prop} {m n : Nat} (run : Safe a s P m)
      (le : m ≤ n) (imp : ∀ t, P t → Q t) : Safe a s Q n

theorem Safe.shift {c : Cmd} {s : Store} {P : Store → Prop} {n : Nat}
    (x : Bits) (h : Safe c s P n) :
    Safe c.shift (x ::: s) (fun t => ∃ r, t = x ::: r ∧ P r) n := by
  induction h with
  | det d r p => exact .det d.shift (r.shift x) ⟨_,rfl,p⟩
  | seq _ _ h g =>
    refine .seq h ?_
    rintro _ ⟨t,rfl,p⟩
    exact g t p
  | choice _ _ h g => exact .choice h g
  | done e p => exact .done e ⟨_,rfl,p⟩
  | more e _ _ h g =>
    refine .more e h ?_
    rintro _ ⟨t,rfl,p⟩
    exact g t p
  | weaken _ le imp ih =>
    refine .weaken ih le ?_
    rintro _ ⟨t,rfl,p⟩
    exact ⟨_,rfl,imp t p⟩

def TotalSelectionCode : Prop :=
  ∀ g v : Prog, ∃ (c : Cmd) (b : Poly),
    (∀ w t n, Exec c (w ::: empty) t n → (t 0).head? = some true →
      ∃ z, (TapeBridge.branch g v w z).1 = true) ∧
    (∀ w z, (TapeBridge.branch g v w z).1 = true →
      ∃ t, Run c (w ::: empty) t (b.val w.length) ∧ (t 0).head? = some true) ∧
    ∀ w, Safe c (w ::: empty) (fun _ => True) (b.val w.length)

end TreeTime.Stack
