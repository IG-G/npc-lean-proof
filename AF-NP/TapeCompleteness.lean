import StackSimple
import StackMap
import StackFold
import StackPrograms

/-!
One-tape NP-completeness. The recognizer and every deterministic reducing
transducer use the transition system of Tape. No compiler hypothesis
or external complexity theorem is assumed.
-/
namespace TreeTime
open Reduction

/-- All input values are serialized. The same deterministic program and
polynomial serve every input, and the final auxiliary stacks are empty. -/
theorem Stack.built (p : Prog) : Stack.Built p := by
  induction p with
  | arg => exact Stack.built_arg
  | nil => exact Stack.built_nil
  | pair _ _ a b => exact Stack.built_pair a b
  | fst _ a => exact Stack.built_fst a
  | snd _ a => exact Stack.built_snd a
  | eq _ _ a b => exact Stack.built_eq a b
  | branch _ _ _ a b c => exact Stack.built_branch a b c
  | comp _ _ a b => exact Stack.built_comp a b
  | map p q a b => exact Stack.built_map p q a b
  | fold _ _ _ _ a b c d => exact Stack.built_fold a b c d

namespace TapeBridge

theorem selection_compiler : SelectionCompiler :=
  Stack.selection_bridge (Stack.selection_code Stack.built)

theorem word_compiler : WordCompiler :=
  Stack.word_bridge (Stack.word_code Stack.built)

/-- Equality of the two language classes on binary words. -/
theorem tape_iff_network (L : Bits → Prop) : Recognized L ↔ NP word L :=
  recognized_iff selection_compiler L

/-- The reduction is computed by a deterministic one-tape machine using
a polynomial number of transitions. The target language has a polynomially
clocked nondeterministic one-tape recognizer. -/
theorem explicit_table_complete : Complete Problem :=
  complete_of_compilers selection_compiler word_compiler

/-- A stronger output contract. Even NO inputs give genuine permutations
of positive degree. The table printed on the tape is the one in the
unrestricted equation, with the physical cycle fixed by numbering. -/
theorem physical_reduction {S A : Type} (m : TapeMachine S A) (q : Poly) :
    ∃ f : Bits → Target,
      Writes (fun w => Binary.encode (tableEntries (f w))) ∧
      ∀ w,
        let y := Binary.encode (tableEntries (f w))
        Binary.parse y = some (tableEntries (f w)) ∧
        (m.Accepts w (q.val w.length) ↔ Problem y) ∧
        (m.Accepts w (q.val w.length) ↔ ∃ R : Lift.Perm (Fin (f w).degree), ∀ i,
          (f w).table.f i = R.f (R.f (Lift.physical (R.f i)))) := by
  obtain ⟨p,b,f,h⟩ := hardness_bits m q
  obtain ⟨Q,B,u,t,enc,blank,det,halt,run⟩ := word_compiler p
  refine ⟨f,⟨Q,B,u,(Poly.X + b).subst t,enc,blank,det,halt,?_⟩,?_⟩
  · intro w
    obtain ⟨eq,_,_,_,work⟩ := h w
    obtain ⟨n,le,out⟩ := run w
    refine ⟨n,Nat.le_trans le ?_,?_⟩
    · simp only [Poly.val_subst,Poly.val]
      exact t.mono (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) work) _)
    · simpa only [eq] using out
  · intro w
    obtain ⟨eq,read,ok,physical,_⟩ := h w
    rw [eq] at read ok
    exact ⟨read,ok,physical⟩

#print axioms TreeTime.Stack.built
#print axioms selection_compiler
#print axioms word_compiler
#print axioms tape_iff_network
#print axioms physical_reduction
#print axioms explicit_table_complete
end TapeBridge
end TreeTime
