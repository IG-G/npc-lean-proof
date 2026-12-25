import TapeCompleteness

/-!
Testing the bit written by a deterministic transducer. Keep one flag in
the finite control and read the output at the head one step after halt.
-/
namespace Count
open TreeTime TreeTime.TapeMachine

namespace Output
variable {S A : Type} (m : TapeMachine S A)
  (halt : ∀ s a b, m.accept s = true → m.step s a b = ⟨s,a,.stay⟩)

include halt in
private theorem fixed (c : Config S A) (done : m.accept c.state = true) :
    m.advance c false = c := by
  have same : (fun j => if j = c.head then c.tape c.head else c.tape j) = c.tape := by
    funext j
    split <;> simp_all only
  simp only [advance,halt _ _ _ done,position,same]

variable [DecidableEq A]

private def reader : TapeMachine (S × Bool) A where
  states := GraphSlots.cross m.states GraphSlots.bits
  alphabet := m.alphabet
  start := (m.start,false)
  blank := m.blank
  input := m.input
  step s a b :=
    let d := m.step s.1 a b
    let flag := s.2 || (m.accept s.1 && decide (a = m.input true))
    ⟨(d.state,flag),d.write,d.move⟩
  accept s := m.accept s.1 && s.2

private def flag (c : Config S A) :=
  m.accept c.state && decide (c.tape c.head = m.input true)

private def mark (c : Config S A) (v : Bool) : Config (S × Bool) A :=
  ⟨c.head,(c.state,v),c.tape⟩

include halt in
private theorem simulate (w : List Bool) (t : Nat) :
    (reader m).run w (fun _ => false) (t+1) =
      mark (m.advance (m.run w (fun _ => false) t) false)
        (flag m (m.run w (fun _ => false) t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have stable (c : Config S A) :
        (flag m c || flag m (m.advance c false)) = flag m (m.advance c false) := by
      cases h : m.accept c.state with
      | false => simp [flag,h]
      | true => rw [fixed m halt c h,Bool.or_self]
    rw [run,ih,run]
    rw [← stable (m.run w (fun _ => false) t)]
    rfl

end Output
open Output

/-- Reading a one-bit output costs one additional transition. The tape
alphabet and input encoding are unchanged. -/
theorem readOutput (f : List Bool → List Bool) (h : TapeBridge.Writes f) :
    ∃ (S A : Type) (m : TapeMachine S A) (q : Poly),
      Function.Injective m.input ∧ (∀ b, m.input b ≠ m.blank) ∧
      (∀ s a, m.step s a false = m.step s a true) ∧
      (∀ s a b, m.accept s = true → m.step s a b = ⟨s,a,.stay⟩) ∧
      ∀ (w : List Bool) (v : Bool), f w = [v] →
        m.accept (m.run w (fun _ => false) (q.val w.length)).state = v := by
  classical
  obtain ⟨S,A,m,q,enc,blank,det,halt,out⟩ := h
  refine ⟨S × Bool,A,reader m,q + Poly.lit 1,enc,blank,?_,?_,?_⟩
  · intro s a
    simp [reader,det]
  · rintro ⟨s,u⟩ a b yes
    have ⟨hs,hu⟩ : m.accept s = true ∧ u = true := Bool.and_eq_true_iff.mp yes
    simp [reader,halt s a b hs,hu]
  intro w v eq
  obtain ⟨t,le,ok⟩ := out w
  obtain ⟨done,head,tape⟩ := ok (fun _ => false)
  have same (n : Nat) (later : t ≤ n) :
      m.run w (fun _ => false) n = m.run w (fun _ => false) t := by
    induction later with
    | refl => rfl
    | step _ ih => rw [run,ih,fixed m halt _ done]
  rw [Poly.val_add,show (Poly.lit 1).val w.length = 1 from rfl,
    simulate m halt,same _ le,fixed m halt _ done]
  change (m.accept (m.run w (fun _ => false) t).state &&
    flag m (m.run w (fun _ => false) t)) = v
  rw [flag,done,head,tape,eq]
  change (true && (true && decide (m.input v = m.input true))) = v
  cases v <;> simp [enc.eq_iff]

#print axioms readOutput
end Count
