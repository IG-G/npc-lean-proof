import StackControlCompile
import StackTape
import TapeBridge

/-!
From stack commands to the two one-tape specifications. For a transducer
the final store must contain only the output. For recognition every
accepting execution must be sound, while the time bound is required on
one accepting execution for each successful choice sequence.
-/
namespace TreeTime.Stack

def WordCode : Prop :=
  ∀ p : Prog, ∃ (c : Cmd) (b : Poly), c.Det ∧
    ∀ w : Bits, Run c (w ::: empty) ((translate p w).1 ::: empty) (b.val w.length)

def SelectionCode : Prop :=
  ∀ g v : Prog, ∃ (c : Cmd) (b : Poly),
    (∀ w t n, Exec c (w ::: empty) t n → (t 0).head? = some true →
      ∃ z, (TapeBridge.branch g v w z).1 = true) ∧
    ∀ w z, (TapeBridge.branch g v w z).1 = true →
      ∃ t, Run c (w ::: empty) t (b.val w.length) ∧ (t 0).head? = some true

/-- The extra instruction reads the answer and enters a halting state.
The stream work only enlarges the argument of a monotone polynomial. -/
private theorem clock_le {n size : Nat} {b : Poly} (le : n ≤ b.val size) (q : Poly)
    (work : Nat) :
    q.val (size + (n+1)) ≤ ((Poly.X + b + Poly.lit 1).subst q).val (size + work) := by
  rw [Poly.val_subst]
  apply q.mono
  have := b.mono (Nat.le_add_right size work)
  simp only [Poly.val]
  omega

theorem word_bridge (h : WordCode) : TapeBridge.WordCompiler := by
  intro p
  obtain ⟨c,b,hd,run⟩ := h p
  obtain ⟨k,S,m,det,forward,_⟩ := compile c true
  obtain ⟨Q,A,u,q,inj,blank,fixed,stop,write⟩ := m.writes (det hd)
  refine ⟨Q,A,u,(Poly.X + b + Poly.lit 1).subst q,inj,blank,fixed,stop,?_⟩
  intro w
  obtain ⟨n,exec,le⟩ := run w
  have halt : m.Halts w true (initial k (translate p w).1) (n+1) := by
    rw [Control.init_bank]
    exact forward w _ n exec
  obtain ⟨t,time,done⟩ := write w _ _ halt
  exact ⟨t,Nat.le_trans time (clock_le le q _),done⟩

theorem selection_bridge (h : SelectionCode) : TapeBridge.SelectionCompiler := by
  intro g v
  obtain ⟨c,b,sound,realize⟩ := h g v
  obtain ⟨k,S,m,_,forward,backward⟩ := compile c false
  obtain ⟨Q,A,u,q,recover,execute⟩ := m.recognizes
  refine ⟨Q,A,u,(Poly.X + b + Poly.lit 1).subst q,?_,?_⟩
  · intro w t accept
    obtain ⟨y,n,halt⟩ := recover w t accept
    obtain ⟨s,j,exec,bit⟩ := backward w y n halt
    exact sound w s j exec (by simpa using bit)
  · intro w z yes
    obtain ⟨s,⟨j,exec,le⟩,bit⟩ := realize w z yes
    have halt := forward w s j exec
    rw [bit] at halt
    obtain ⟨choices,t,time,accept⟩ := execute w _ _ halt
    exact ⟨choices,t,Nat.le_trans time (clock_le le q _),accept⟩

#print axioms word_bridge
#print axioms selection_bridge
end TreeTime.Stack
