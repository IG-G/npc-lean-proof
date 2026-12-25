import TapeCompleteness
import StackControlTotal
import StackTapeTotal

/-!
The every-branch formulation. The recognizer has separate accepting and
rejecting halts. Its input symbols are distinct and nonblank. No clock
appears in the definition of a successful run. Instead we prove that
every sequence of choices reaches a halting state within one polynomial.
-/
namespace TreeTime.TapeBridge

def Decides (L : Bits → Prop) : Prop :=
  ∃ (S A : Type) (m : TapeMachine S A) (halt : S → Bool) (q : Poly),
    Function.Injective m.input ∧ (∀ b, m.input b ≠ m.blank) ∧
    (∀ s, m.accept s = true → halt s = true) ∧
    (∀ s a b, halt s = true → m.step s a b = ⟨s,a,.stay⟩) ∧
    (∀ w z, ∃ t ≤ q.val w.length, halt (m.run w z t).state = true) ∧
    ∀ w, L w ↔ ∃ z t, m.accept (m.run w z t).state = true

/-- Only the halting condition uses a polynomial in the preceding definition.
Absorption lets us recover the external-clock convention. -/
theorem Decides.recognized {L : Bits → Prop} (d : Decides L) : Recognized L := by
  obtain ⟨S,A,m,halt,q,_,_,_,stop,all,ok⟩ := d
  refine ⟨S,A,m,q,fun w => (ok w).trans ?_⟩
  constructor
  · rintro ⟨z,t,yes⟩
    obtain ⟨u,le,done⟩ := all w z
    by_cases small : t ≤ u
    · exact ⟨z,t,Nat.le_trans small le,yes⟩
    have same (v : Nat) (later : u ≤ v) : (m.run w z v).state = (m.run w z u).state := by
      induction later with
      | refl => rfl
      | step _ ih => rw [TapeMachine.run,TapeMachine.advance]; simp only [ih,stop _ _ _ done]
    exact ⟨z,u,le,(congrArg m.accept (same t (by omega))).symm.trans yes⟩
  · rintro ⟨z,t,_,ok⟩
    exact ⟨z,t,ok⟩

private theorem selector_decides (codes : Stack.TotalSelectionCode) {L : Bits → Prop}
    (np : NP word L) : Decides L := by
  obtain ⟨g,v,_,ok,_⟩ := stream_form np
  obtain ⟨c,b,sound,realize,safe⟩ := codes g v
  let k := Stack.Control.bound c
  let m := (Stack.Control.build k c).close false
  let q := (Poly.X + b + Poly.lit 1).subst StackTape.clock
  refine ⟨_,_,StackTape.machine m,StackTape.halted m,q,
    StackTape.input_inj m,StackTape.input_ne m,StackTape.halted_accept m,
    StackTape.halted_absorbs m,?_,?_⟩
  · intro w z
    have total := Stack.Control.total (safe w)
    obtain ⟨t,le,done⟩ := StackTape.halts_all m w _ total z
    refine ⟨t,?_,done⟩
    simpa only [q,Poly.val_subst,Poly.val_add,Poly.val,Nat.add_assoc] using le
  intro w
  constructor
  · intro yes
    obtain ⟨z,hz⟩ := (ok w).mp yes
    obtain ⟨s,⟨j,run,_⟩,bit⟩ := realize w z hz
    have h : m.Halts w true (Stack.Control.project k s) (j+1) :=
      (Stack.Control.faithful c false w true _ _).mpr ⟨s,j,run,by simp [bit],rfl,rfl⟩
    obtain ⟨choices,t,u,_,eq,out⟩ := StackTape.realize m h
    exact ⟨choices,t,by rw [eq,StackTape.accept_ready]; exact out⟩
  · rintro ⟨z,t,yes⟩
    obtain ⟨u,y,n,path,done⟩ := StackTape.recover m w z m.start (Stack.initial k w) 0 t
      (StackTape.initial_eq m w) (by rwa [Nat.zero_add])
    have h : m.Halts w true y n := ⟨u,path,done⟩
    obtain ⟨s,j,run,bit,_,_⟩ := (Stack.Control.faithful c false w true y n).mp h
    exact (ok w).mpr (sound w s j run (by simpa using bit))

theorem decides_iff_network (L : Bits → Prop) : Decides L ↔ NP word L :=
  ⟨fun h => of_tape h.recognized,selector_decides (Stack.selection_total Stack.built)⟩

theorem decides_iff_clocked (L : Bits → Prop) : Decides L ↔ Recognized L :=
  (decides_iff_network L).trans (tape_iff_network L).symm

/-- Both membership and many-one hardness refer to the same one-tape
model. Every branch halts within polynomial time. Reductions are
deterministic and leave only the answer word on the tape. -/
theorem unrestricted_np_complete :
    Decides Problem ∧ ∀ L, Decides L → ∃ f, Writes f ∧ ∀ w, L w ↔ Problem (f w) :=
  ⟨(decides_iff_clocked Problem).mpr explicit_table_complete.1,
    fun L h => explicit_table_complete.2 L h.recognized⟩

#print axioms Decides.recognized
#print axioms decides_iff_network
#print axioms decides_iff_clocked
#print axioms unrestricted_np_complete
end TreeTime.TapeBridge
