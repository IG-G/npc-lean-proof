import CompareBalance
import CompareClasses
import ComparePair
import CompareValid
import CountAudit

/-!
The input language consists of framed pairs of canonical, nonempty
permutation tables. The degree of each table is read from its own rows.
In particular, malformed inputs cannot create a spurious equality 0 = 0.
-/
namespace Count.Compare
open TreeTime TapeBridge Reduction

noncomputable def fibre (t : Target) : Nat :=
  card (Lift.Solutions t.table.f Lift.physical)

def problem (r : Relation) (w : Bits) : Prop :=
  ∃ a b : Target, pairOf a b = w ∧ r (fibre a) (fibre b)

def valid (w : Bits) : Bool :=
  canonical (splitWord w).1 && canonical (splitWord w).2

theorem valid_iff (w : Bits) : valid w = true ↔ ∃ a b, pairOf a b = w := by
  simp only [valid,Bool.and_eq_true,canonical_iff]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have ne : (splitWord w).1 ≠ [] := by
      intro empty
      have h := (canonical_iff _).mpr ⟨a,ha⟩
      rw [empty] at h
      exact (by decide : canonical [] ≠ true) h
    exact ⟨a,b,by rw [pairOf,ha,hb,split_sound w ne]⟩
  · rintro ⟨a,b,rfl⟩
    rw [pairOf,split_frame]
    exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩

theorem valid_time : P word (fun w => D.bit (valid w)) := by
  have x := canonical_time.pull (fun w => (splitWord w).1) split_time.fst
  have y := canonical_time.pull (fun w => (splitWord w).2) split_time.snd
  refine (x.cond y (P.const word (.bit false))).cast ?_
  intro w
  unfold valid
  cases canonical (splitWord w).1 <;> rfl

theorem on_pair (r : Relation) (a b : Target) :
    problem r (pairOf a b) ↔ r (multiplicity (printed a)) (multiplicity (printed b)) := by
  have read (t : Target) : multiplicity (printed t) = fibre t := on_target t
  constructor
  · rintro ⟨c,d,eq,h⟩
    have same := congrArg splitWord eq
    rw [pairOf,pairOf,split_frame,split_frame,Prod.mk.injEq] at same
    rw [← same.1,← same.2,read,read]
    exact h
  · intro h
    exact ⟨a,b,rfl,by rwa [read,read] at h⟩

theorem reject {w : Bits} (no : valid w ≠ true) (r : Relation) : ¬ problem r w := by
  rintro ⟨a,b,h,_⟩
  exact no ((valid_iff _).mpr ⟨a,b,h⟩)

private theorem precompose (u : Bits → Bits) (p : P word (fun w => word (u w))) :
    SharpP (fun w => multiplicity (u w)) := by
  obtain ⟨a,gen,count⟩ := membership.network
  exact NetworkCount.sharp ⟨fun w => a (u w),gen.pull u p,fun w => count (u w)⟩

private theorem empty_count : multiplicity [] = 0 :=
  Nat.eq_zero_of_not_pos (mt (positive_iff _).mp (DefinitionAudit.invalid [] (.inr rfl)))

theorem one_count : multiplicity [false] = 1 := by
  let c : Fin 1 → Fin 1 := id
  have b : DefinitionAudit.Bij c := ⟨fun _ _ h => h,fun i => ⟨i,rfl⟩⟩
  have count := Audit.on_table (by decide) c b [false] (by decide)
  refine count.eq.symm.trans (Size.eq ?_)
  let a : Audit.Solutions (by decide) c := ⟨c,b,by intro i; apply Subsingleton.elim⟩
  exact ⟨⟨[a],by simp,fun x => List.mem_singleton.mpr (Subtype.ext
    (funext fun i => Subsingleton.elim _ _))⟩,rfl⟩

/-- On invalid inputs the two counting functions have values zero and
one. Both equality and strict greater-than then reject. -/
theorem problem_counts (r : Relation) (bad : ¬ r 0 1) : ByCounts r (problem r) := by
  let x (w : Bits) := if valid w then (splitWord w).1 else []
  let y (w : Bits) := if valid w then (splitWord w).2 else [false]
  have px : P word (fun w => word (x w)) :=
    (valid_time.cond split_time.fst (P.const word (word []))).cast
      (fun w => by unfold x; split <;> rfl)
  have py : P word (fun w => word (y w)) :=
    (valid_time.cond split_time.snd (P.const word (word [false]))).cast
      (fun w => by unfold y; split <;> rfl)
  refine ⟨_,_,precompose x px,precompose y py,fun w => ?_⟩
  by_cases ok : valid w = true
  · obtain ⟨a,b,rfl⟩ := (valid_iff w).mp ok
    rw [on_pair]
    unfold pairOf at ok
    simp only [x,y,ok,↓reduceIte,pairOf,split_frame]
  · simp only [x,y,ite_eq_right ok,empty_count,one_count,bad,reject ok r]

#guard valid (frame [false] (Binary.encode [2,0,1]))
#guard !valid []
#guard !valid (frame [false] [])
#guard !valid (frame [false,false] [false])
#guard !valid (frame [true,false,false] [false])

#print axioms valid_iff
#print axioms valid_time
#print axioms on_pair
#print axioms reject
#print axioms problem_counts
end Count.Compare
