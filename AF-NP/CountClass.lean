import CountWords
import CountDivide

/-!
The certificate definition of #P on binary words. Every bit is counted.
The verifier is deterministic with a polynomial clock on the pair.
-/
namespace Count
open TreeTime TapeBridge
abbrev FunctionOnWords := Bits → Nat

def pairLength (w : Bits) (b : Nat) : Nat := (frame w (List.replicate b false)).length

theorem pair_length (w : Bits) (b : Nat) : pairLength w b = b + (w.length + (w.length + 1)) := by
  simp [pairLength,frame]

theorem frame_length (w : Bits) {b : Nat} (z : Fin b → Bool) :
    (frame w (List.ofFn z)).length = pairLength w b := by
  simp [pairLength,frame]

theorem cert_size {S A : Type} (m : TapeMachine S A) (w : Bits) (b t : Nat) :
    Size (Certs m w b t) (card (Certs m w b t)) :=
  (size_bits (Lift.Cover.fin b)).part _

/-- Acceptance is tested at a single time. Determinism makes the
all-false choice stream in Certs immaterial. -/
def SharpP (f : FunctionOnWords) : Prop :=
  ∃ (S A : Type) (m : TapeMachine S A) (p q : Poly),
    Function.Injective m.input ∧ (∀ b, m.input b ≠ m.blank) ∧
    (∀ s a, m.step s a false = m.step s a true) ∧
    (∀ s a b, m.accept s = true → m.step s a b = ⟨s,a,.stay⟩) ∧
    ∀ w : Bits,
      let b := p.val w.length
      Size (Certs m w b (q.val (pairLength w b))) (f w)

def NetworkCount (f : FunctionOnWords) : Prop :=
  ∃ a : Bits → Net, P word (fun w => (a w).code) ∧
    ∀ w, Size (Labellings (a w)) (f w)

/-- One query followed by deterministic polynomial-time processing of the
original input and the count in binary. Both machines are total on words. -/
def Metric (f g : FunctionOnWords) : Prop :=
  ∃ pre post : Bits → Bits, Writes pre ∧ Writes post ∧
    ∀ w, post (frame w (bits (g (pre w)))) = bits (f w)

def SharpPComplete (g : FunctionOnWords) : Prop :=
  SharpP g ∧ ∀ f, SharpP f → Metric f g

theorem translate_writes (p : Prog) : Writes (fun w => (translate p w).1) := by
  obtain ⟨b,ok⟩ := translate_polynomial p
  obtain ⟨S,A,m,q,enc,blank,det,halt,run⟩ := word_compiler p
  refine ⟨S,A,m,(Poly.X + b).subst q,enc,blank,det,halt,fun w => ?_⟩
  obtain ⟨t,le,done⟩ := run w
  refine ⟨t,Nat.le_trans le ?_,done⟩
  simp only [Poly.val_subst,Poly.val]
  exact q.mono (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) (ok w)) _)

theorem write_image {X : Type} (u v : X → Bits)
    (h : P (fun x => word (u x)) (fun x => word (v x))) :
    ∃ f, Writes f ∧ ∀ x, f (u x) = v x := by
  obtain ⟨p,hp⟩ := h
  refine ⟨_,translate_writes p,fun x => ?_⟩
  simp only [translate,packWord_eq,BitRun.value,hp,unpackWord_eq]

theorem write_word (v : Bits → Bits) (h : P word (fun w => word (v w))) : Writes v := by
  obtain ⟨f,w,eq⟩ := write_image id v h
  exact (show f = v from funext eq) ▸ w

#print axioms cert_size
#print axioms write_image
#print axioms write_word
end Count
