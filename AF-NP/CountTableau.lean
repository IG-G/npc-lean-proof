import CountFrame
import CountBlock

/-!
For a fixed certificate the deterministic tableau has exactly one possible
labelling. The grid retains the whole certificate, including bits beyond
the last column of the tableau.
-/
namespace Count
open TreeTime TreeTime.TapeMachine
variable {S A : Type} (m : TapeMachine S A)

namespace Deterministic
variable (w : List Bool) {t : Nat}

private def expected (i j : Axis t) :=
  cell (m.run w (fun _ => false) i.val) j.val

private theorem transition (i j : Axis t) (lt : i.val < t) :
    m.update false (decide (j.val = 0)) (expected m w i (prev j)) (expected m w i j)
      (expected m w i (next j)) = expected m w (next i) j := by
  have bound := Nat.lt_of_le_of_lt (m.head_le w (fun _ => false) i.val) i.isLt
  unfold expected
  rw [show (next i).val = i.val + 1 from ite_eq_left (Nat.succ_lt_succ lt), run]
  exact m.update_cell _ _ _ (t+1) j.isLt bound

variable [DecidableEq S] [DecidableEq A]

private theorem canonical (ok : m.accept (m.run w (fun _ => false) t).state = true)
    (s : Site t) : strict m (localBits w (m.tableau w (fun _ => false)) s) := by
  obtain ⟨i,j⟩ := s
  let a := localBits w (m.tableau w (fun _ => false)) (i,j)
  have here : shows a .here (expected m w i j) := fun _ => rfl
  refine ⟨⟨?_,?_,?_⟩,rfl⟩
  · intro first
    have et : i.val = 0 := of_decide_eq_true first
    rw [start_cell]
    unfold expected at here
    rw [et,run] at here
    exact here
  · intro more l c r hl hc hr
    have ne : i.val ≠ t := of_decide_eq_false more
    have left : shows a .prev (expected m w i (prev j)) := fun _ => rfl
    have right : shows a .next (expected m w i (next j)) := fun _ => rfl
    rw [shows_unique hl left,shows_unique hc here,shows_unique hr right]
    change shows a .later (m.update false (decide (j.val = 0)) _ _ _)
    rw [transition m w i j (by omega)]
    exact fun _ => rfl
  · intro last c hc
    have et : i.val = t := of_decide_eq_true last
    rw [shows_unique hc here,expected,et]
    unfold cell
    split <;> first | exact ok | trivial

private theorem determined (v : Name S A t → Bool)
    (h : ∀ s, strict m (localBits w v s)) :
    v = m.tableau w (fun _ => false) := by
  have rows (k : Nat) (lt : k < t+1) (j : Axis t) :
      shows (localBits w v (⟨k,lt⟩,j)) .here (expected m w ⟨k,lt⟩ j) := by
    induction k generalizing j with
    | zero =>
      have first := (h (⟨0,lt⟩,j)).1.1 rfl
      rw [start_cell] at first
      exact first
    | succ k ih =>
      have le : k < t+1 := by omega
      let i : Axis t := ⟨k,le⟩
      let a := localBits w v (i,j)
      have more : a .last = false := decide_eq_false (show k ≠ t by omega)
      have step := (h (i,j)).1.2.1 more _ _ _ (ih le (prev j)) (ih le j) (ih le (next j))
      rw [(h (i,j)).2] at step
      change shows a .later (m.update false (decide (j.val = 0))
        (expected m w i (prev j)) (expected m w i j) (expected m w i (next j))) at step
      rw [transition m w i j (Nat.lt_of_succ_lt_succ lt)] at step
      change shows (localBits w v (next i,j)) .here _ at step
      rw [show next i = ⟨k+1,lt⟩ from Fin.ext (ite_eq_left lt)] at step
      exact step
  funext n
  rcases n with i | ⟨⟨i,j⟩,c⟩
  · exact (h (i,i)).2
  · exact rows i.val i.isLt j c

private theorem accepted (v : Name S A t → Bool)
    (h : ∀ s, strict m (localBits w v s)) :
    m.accept (m.run w (fun _ => false) t).state = true := by
  rw [determined m w v h] at h
  let last : Axis t := ⟨t,Nat.lt_succ_self _⟩
  let head : Axis t :=
    ⟨(m.run w (fun _ => false) t).head, Nat.lt_succ_of_le (m.head_le w _ t)⟩
  have ok := (h (last,head)).1.2.2 (decide_eq_true (show t = t from rfl))
    (expected m w last head) (fun _ => rfl)
  simpa only [expected,last,head,cell,↓reduceIte,final] using ok

variable {b : Nat}

private theorem get_input (j : Nat) :
    inputBit w j = w[j]?.getD false := by
  by_cases lt : j < w.length <;> simp [inputBit,lt]

private theorem frame_bit (z : Fin b → Bool) (j : Nat) :
    inputBit (frame w (List.ofFn z)) j =
      if h : j < b then z ⟨j,h⟩ else inputBit (frame w (List.replicate b false)) j := by
  simp only [get_input,frame]
  split
  · next lt =>
      rw [List.getElem?_append_left (by simpa using lt),List.getElem?_ofFn,dite_eq_left lt]
      rfl
  · next ge =>
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt ge),
        List.getElem?_append_right (l₁ := List.replicate b false)
          (by simpa using Nat.le_of_not_lt ge)]
      simp

private theorem query_read (v : Fin b ⊕ Name S A t → Bool) (s : Site t) :
    Block.read v id ∘ (queryGrid m w b t).arg s =
      localBits (frame w (List.ofFn (v ∘ Sum.inl))) (v ∘ Sum.inr) s := by
  funext i
  cases i <;> try rfl
  · simp [queryGrid,localBits,probe,Block.read,Sum.map,frame]
  · simp only [queryGrid,localBits,probe,Function.comp_apply,frame_bit]
    split <;> rfl

private theorem query_iff (v : Fin b ⊕ Name S A t → Bool) :
    (∀ s, strict m (Block.read v id ∘ (queryGrid m w b t).arg s)) ↔
      ∀ s : Site t, strict m (localBits (frame w (List.ofFn (v ∘ Sum.inl))) (v ∘ Sum.inr) s) := by
  exact forall_congr' (fun s => iff_of_eq (congrArg (strict m) (query_read m w v s)))

end Deterministic

open Deterministic
variable [DecidableEq S] [DecidableEq A]

/-- Every accepted certificate determines one tableau. All choice wires
are fixed, including the last row where there is no transition. -/
noncomputable def tableauIso (w : List Bool) (b t : Nat) :
    Iso (Certs m w b t) (LocalSol (queryGrid m w b t) (strict m)) where
  toFun z :=
    let v : Fin b ⊕ Name S A t → Bool :=
      Block.read z.val (m.tableau (frame w (List.ofFn z.val)) (fun _ => false))
    ⟨v,(query_iff m w v).mpr (canonical m _ z.property)⟩
  invFun x := ⟨x.val ∘ Sum.inl,accepted m _ _ ((query_iff m w x.val).mp x.property)⟩
  left _ := Subtype.ext rfl
  right x := by
    have eq := determined m _ _ ((query_iff m w x.val).mp x.property)
    apply Subtype.ext
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact (congrFun eq j).symm

#print axioms tableauIso
end Count
