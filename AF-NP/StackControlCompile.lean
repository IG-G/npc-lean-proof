import StackControlParse

/-! Close the compiled code. An additional live state reads the output
bit of register zero. The only other new states halt. For a transducer
the read is ignored and every completed execution signals true. -/
namespace TreeTime.Stack
namespace Control
variable {k : Nat} {S : Type} {m : Machine k S}

theorem init_bank (k : Nat) (w : Bits) : initial k w = project k (w ::: empty) := by
  funext i
  simp only [initial,project,Fin.ext_iff,Fin.val_zero]
  cases i.val <;> rfl

namespace Code
variable (a : Code k) (all : Bool)

abbrev State := a.Q ⊕ Unit ⊕ Bool

def finish : State a := .inr (.inl ())

def dispatch (r : Option a.Q) : State a := r.elim a.finish Sum.inl

def close : Machine k a.State where
  states := GraphSAT.combine a.cover (GraphSAT.combine one GraphSlots.bits)
  start := .inl a.start
  stop
    | .inl _ => none
    | .inr (.inl _) => none
    | .inr (.inr b) => some b
  step
    | .inl i,h,z =>
      let action := a.step i h z
      (a.dispatch action.1,action.2)
    | .inr (.inl _),h,_ => (.inr (.inr (all || h 0 == some true)),.nop)
    | .inr (.inr b),_,_ => (.inr (.inr b),.nop)

def place : Place a (a.close all) where
  atState := Sum.inl
  exit := a.finish
  active _ := rfl
  step _ _ _ := rfl

theorem close_det (h : a.Det) : (a.close all).Det := by
  rintro (i | u | b) x
  · simp only [close,h i x]
  · rfl
  · rfl

theorem finish_step (t : Store) :
    (a.close all).Steps a.finish (project k t)
      (.inr (.inr (all || (t 0).head? == some true))) (project k t) 1 :=
  .cons false rfl (.refl _ _)

theorem finish_only (s : Store) {q : State a} {y : Bank k} {r : Nat} {b : Bool}
    (steps : (a.close all).Steps a.finish (project k s) q y r)
    (stop : (a.close all).stop q = some b) :
    (all || (s 0).head? == some true) = b ∧ y = project k s ∧ r = 1 := by
  cases steps with
  | refl => contradiction
  | cons _ _ tail =>
    cases tail with
    | refl => exact ⟨Option.some.inj stop,rfl,rfl⟩
    | cons _ go _ => contradiction

end Code

/-- Exact correspondence for both accepting and rejecting executions,
including the entire finite bank and the final control transition. -/
theorem faithful (c : Cmd) (all : Bool) (w : Bits) (b : Bool) (y : Bank (bound c)) (n : Nat) :
    ((build (bound c) c).close all).Halts w b y n ↔
      ∃ (t : Store) (j : Nat), Exec c (w ::: empty) t j ∧
        (all || (t 0).head? == some true) = b ∧ y = project (bound c) t ∧ n = j+1 := by
  let a := build (bound c) c
  constructor
  · rintro ⟨q,h,stop⟩
    rw [init_bank] at h
    obtain ⟨t,j,r,exec,tail,cost⟩ := backward c (w ::: empty) (m := a.close all)
      (q := q) (by rw [stop]; simp) (Nat.le_refl _) (a.place all) h
    obtain ⟨out,eq,one⟩ := a.finish_only all t tail stop
    exact ⟨t,j,exec,out,eq,by omega⟩
  · rintro ⟨t,j,exec,rfl,rfl,rfl⟩
    refine ⟨.inr (.inr (all || (t 0).head? == some true)),?_,rfl⟩
    rw [init_bank]
    exact append (forward exec (Nat.le_refl _) (a.place all)) (a.finish_step all t)

#print axioms faithful
end Control

/-- Finite control and a fixed number of registers implement the command
on every input. Deterministic source code has no bit-dependent transitions. -/
theorem compile (c : Cmd) (all : Bool) :
    ∃ (k : Nat) (S : Type) (m : Machine k S),
      (c.Det → m.Det) ∧
      (∀ w t n, Exec c (w ::: empty) t n →
        m.Halts w (all || (t 0).head? == some true) (fun i => t i.val) (n+1)) ∧
      ∀ w y n, m.Halts w true y n →
        ∃ t j, Exec c (w ::: empty) t j ∧ (all || (t 0).head? == some true) = true := by
  let a := Control.build (Control.bound c) c
  refine ⟨Control.bound c,a.State,a.close all,fun h => a.close_det all (Control.determined _ c h),
    ?_,?_⟩
  · intro w t n exec
    exact (Control.faithful c all w _ _ _).mpr ⟨t,n,exec,rfl,rfl,rfl⟩
  · intro w y n h
    obtain ⟨t,j,exec,out,_⟩ := (Control.faithful c all w true y n).mp h
    exact ⟨t,j,exec,out⟩

#print axioms compile
end TreeTime.Stack
