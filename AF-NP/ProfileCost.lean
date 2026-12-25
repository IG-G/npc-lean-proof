import ProfileCycles

/-! Counting Boolean choices on independent blocks. In the four-position
case we enumerate every Boolean colouring, independently of the formula
for the number of cycles by least representatives. -/
namespace Count.Profile
open FourPositions
variable {A B : Type} {n m t : Nat}

def Cost (A : Type) (n : Nat) := Size A (2 ^ n)

theorem Cost.congr (h : Cost A n) (e : Iso A B) : Cost B n := Size.congr h e

theorem Cost.prod (h : Cost A n) (k : Cost B m) : Cost (A × B) (n+m) := by
  rw [Cost,Nat.pow_add]
  exact Size.prod h k

def splitPi {C : Fin (t+1) → Type} :
    Iso ((i : Fin (t+1)) → C i) (C 0 × ((i : Fin t) → C i.succ)) where
  toFun f := (f 0,fun j => f j.succ)
  invFun v := Fin.cases v.1 v.2
  left f := by funext i; cases i using Fin.cases <;> rfl
  right _ := rfl

theorem cost_sum {C : Fin t → Type} (w : Fin t → Nat) (h : ∀ i, Cost (C i) (w i)) :
    Cost ((i : Fin t) → C i) (List.ofFn w).sum := by
  induction t with
  | zero =>
    have u (f : (i : Fin 0) → C i) : f = (fun i => Fin.elim0 i) :=
      funext fun i => Fin.elim0 i
    exact ⟨⟨[fun i => Fin.elim0 i],by simp,
      fun f => List.mem_singleton.mpr (u f)⟩,rfl⟩
  | succ t ih =>
    rw [List.ofFn_succ,List.sum_cons]
    exact ((h 0).prod (ih (C := fun i => C i.succ) (fun i => w i.succ)
      (fun i => h i.succ))).congr splitPi.symm

theorem cost_all {C : Fin t → Type} (h : ∀ i, Cost (C i) n) :
    Cost ((i : Fin t) → C i) (n*t) := by
  have eq : (List.ofFn (fun _ : Fin t => n)).sum = n*t := by
    clear h C
    induction t with
    | zero => rfl
    | succ t ih => rw [List.ofFn_succ,List.sum_cons,ih,Nat.mul_succ,Nat.add_comm]
  rw [← eq]
  exact cost_sum _ h

private def vars := GraphSlots.cross GraphSlots.bits
  (GraphSlots.cross GraphSlots.bits (GraphSlots.cross GraphSlots.bits GraphSlots.bits))

private def look (b : Bool × Bool × Bool × Bool) : Point → Bool
  | .A => b.1
  | .B => b.2.1
  | .C => b.2.2.1
  | .D => b.2.2.2

private def entries : Lift.Cover (Point → Bool) :=
  ⟨vars.xs.map look,List.Pairwise.map _ (by
    intro x y h e
    exact h (Prod.ext (congrFun e .A) (Prod.ext (congrFun e .B)
      (Prod.ext (congrFun e .C) (congrFun e .D))))) vars.nodup,
    fun u => List.mem_map.mpr ⟨(u .A,u .B,u .C,u .D),vars.all _,by
      funext i; cases i <;> rfl⟩⟩

private def keep (f : Action) (u : Point → Bool) : Option (Inv f) :=
  if h : u (f .A) = u .A ∧ u (f .B) = u .B ∧ u (f .C) = u .C ∧ u (f .D) = u .D
  then some ⟨u,by
    intro i; cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2⟩
  else none

private theorem four (f : Action)
    (h : (entries.xs.filterMap (keep f)).length = 2^cycles f) : Cost (Inv f) (cycles f) := by
  have fst (a) (b : Inv f) (e : keep f a = some b) : a = b.val := by
    unfold keep at e
    split at e
    · exact congrArg Subtype.val (Option.some.inj e)
    · contradiction
  exact ⟨⟨entries.xs.filterMap (keep f),
    List.Pairwise.filterMap _ (by
      intro i j ne b e c d eq
      subst c
      exact ne ((fst i b e).trans (fst j b d).symm)) entries.nodup,
    fun b => List.mem_filterMap.mpr ⟨b.val,entries.all _,by
      simp only [keep,b.property, and_self, dite_true]⟩⟩,h⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem cost_p (a : Six) : Cost (Inv (p a)) (cycles (p a)) := by
  apply four
  obtain ⟨c,i⟩ := a
  cases c <;> cases i <;> decide

theorem cost_Dp (a : Six) : Cost (Inv (D ∘ p a)) (cycles (D ∘ p a)) := by
  apply four
  obtain ⟨c,i⟩ := a
  cases c <;> cases i <;> decide

theorem cost_F (a b : Six) : Cost (Inv (F a b)) (cycles (F a b)) := by
  apply four
  obtain ⟨c,i⟩ := a
  obtain ⟨d,j⟩ := b
  cases d <;> cases j <;> cases c <;> cases i <;> decide

theorem cost_edgeSource (a b : Six) : Cost (Inv (edgeSource a b)) (cycles (edgeSource a b)) := by
  apply four
  obtain ⟨c,i⟩ := a
  obtain ⟨d,j⟩ := b
  cases d <;> cases j <;> cases c <;> cases i <;> decide

theorem cost_U (a b : Six) : Cost (Inv (U a b)) (cycles (U a b)) := by
  apply four
  obtain ⟨c,i⟩ := a
  obtain ⟨d,j⟩ := b
  cases d <;> cases j <;> cases c <;> cases i <;> decide

end Count.Profile
