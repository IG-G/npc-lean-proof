import BilinearBase

/-! Cubing a permutation. A cycle of length divisible by three
contributes three orbits of the cube. Every other cycle contributes
one. Length means the least positive return time. -/
namespace Bilinear
open Completion (Reach cycles)
open Count.Profile (cube)
variable {A : Type}

namespace Period

private theorem walk {f : A → A} {x y : A} :
    Reach f x y ↔ ∃ k, iter f k x = y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | step _ ih =>
      obtain ⟨k,rfl⟩ := ih
      exact ⟨k+1,rfl⟩
  · rintro ⟨k,rfl⟩
    induction k with
    | zero => exact .refl
    | succ k ih => exact ih.step

private theorem first (l : Lift.Cover A) (R : Lift.Perm A) (x : A) :
    ∃ k, 0 < k ∧ iter R.f k x = x ∧ ∀ j, 0 < j → iter R.f j x = x → k ≤ j := by
  obtain ⟨n,eq⟩ := walk.mp
    ((Reach.step (Reach.refl (x := x) (f := R.f))).symm l.xs l.all R.inj)
  have ex : ∃ t, 0 < t ∧ iter R.f t x = x := ⟨1+n,by omega,by rw [iter_add]; exact eq⟩
  obtain ⟨t,pos,ret⟩ := ex
  clear eq n
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases earlier : ∃ j, j < t ∧ 0 < j ∧ iter R.f j x = x
    · obtain ⟨j,lt,hj,he⟩ := earlier
      exact ih j lt hj he
    exact ⟨t,pos,ret,fun j hj he => Nat.le_of_not_gt fun lt => earlier ⟨j,lt,hj,he⟩⟩

end Period

/-- Least positive return time at x, including length one at fixed points. -/
noncomputable def cycleLength (l : Lift.Cover A) (R : Lift.Perm A) (x : A) : Nat :=
  Classical.choose (Period.first l R x)

theorem cycleLength_spec (l : Lift.Cover A) (R : Lift.Perm A) (x : A) :
    0 < cycleLength l R x ∧ iter R.f (cycleLength l R x) x = x ∧
    ∀ j, 0 < j → iter R.f j x = x → cycleLength l R x ≤ j :=
  Classical.choose_spec (Period.first l R x)

/-- Count exactly the cycles of length divisible by three.
Completion.cycles counts the last occurrence in each represented orbit. -/
noncomputable def thirds (l : Lift.Cover A) (R : Lift.Perm A) : Nat :=
  cycles R.f (l.xs.filter fun x => cycleLength l R x % 3 == 0)

namespace Period

variable (l : Lift.Cover A) (R : Lift.Perm A)

private theorem constant {x y : A} (h : Reach R.f x y) :
    cycleLength l R y = cycleLength l R x := by
  induction h with
  | refl => rfl
  | @step z _ ih =>
    have eq (n : Nat) : iter R.f n (R.f z) = R.f (iter R.f n z) := by
      change iter R.f n (iter R.f 1 z) = iter R.f (n+1) z
      rw [← iter_add,Nat.add_comm]
    obtain ⟨p,h,j⟩ := cycleLength_spec l R z
    obtain ⟨p',h',j'⟩ := cycleLength_spec l R (R.f z)
    rw [eq] at h'
    exact (Nat.le_antisymm (j' _ p ((eq _).trans (congrArg R.f h)))
      (j _ p' (R.inj h'))).trans ih

private theorem multiple {x : A} (div : cycleLength l R x % 3 = 0)
    (k : Nat) (eq : iter R.f k x = x) : k % 3 = 0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hz : 0 < k
    · obtain ⟨pos,ret,minimal⟩ := cycleLength_spec l R x
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (minimal k hz eq)
      rw [iter_add,ret] at eq
      have := ih j (by omega) eq
      omega
    omega

private theorem cubeIter (x : A) (k : Nat) :
    iter (cube R.f) k x = iter R.f (3*k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter,ih,Nat.mul_succ,iter_add]
    rfl

private theorem cubeInj : Function.Injective (cube R.f) :=
  R.inj.comp (R.inj.comp R.inj)

private theorem linked (x : A) {i : Nat} (hi : i = 1 ∨ i = 2) :
    Reach (cube R.f) x (iter R.f i x) ↔ cycleLength l R x % 3 ≠ 0 := by
  constructor
  · intro h div
    obtain ⟨k,eq⟩ := walk.mp (h.symm l.xs l.all (cubeInj R))
    rw [cubeIter,← iter_add] at eq
    have := multiple l R div _ eq
    omega
  · intro h
    have ret := (cycleLength_spec l R x).2.1
    have twice : iter R.f (2*cycleLength l R x) x = x := by
      rw [Nat.two_mul,iter_add,ret]
      exact ret
    have ex : ∃ n, (n = cycleLength l R x ∨ n = 2*cycleLength l R x) ∧
        (n+i)%3 = 0 := by
      by_cases good : (cycleLength l R x + i)%3 = 0
      · exact ⟨_,.inl rfl,good⟩
      refine ⟨_,.inr rfl,?_⟩
      rw [Nat.add_mod] at good
      rw [Nat.add_mod,Nat.mul_mod]
      have r : cycleLength l R x % 3 = 1 ∨ cycleLength l R x % 3 = 2 := by omega
      rcases hi with rfl | rfl <;> rcases r with r | r <;>
        rw [r] at good ⊢ <;> first | rfl | exact False.elim (good rfl)
    obtain ⟨n,hn,div⟩ := ex
    have back : iter R.f n x = x := by rcases hn with rfl | rfl <;> assumption
    apply walk.mpr
    refine ⟨(n+i)/3,?_⟩
    rw [cubeIter,show 3*((n+i)/3) = n+i by omega,iter_add,back]

include l in
private theorem cycles_perm {f : A → A} (inj : Function.Injective f)
    {xs ys : List A} (perm : xs.Perm ys) : cycles f xs = cycles f ys := by
  classical
  induction perm with
  | nil => rfl
  | @cons a xs ys p ih =>
    have eq : Completion.Hits f a xs ↔ Completion.Hits f a ys := by
      exact ⟨fun ⟨i,hi,h⟩ => ⟨i,p.mem_iff.mp hi,h⟩,fun ⟨i,hi,h⟩ => ⟨i,p.mem_iff.mpr hi,h⟩⟩
    rw [cycles,cycles,eq,ih]
  | swap a b xs =>
    have same : Reach f b a ↔ Reach f a b :=
      ⟨fun h => h.symm l.xs l.all inj,fun h => h.symm l.xs l.all inj⟩
    simp only [cycles,Completion.hits_cons,same]
    by_cases h : Reach f a b
    · have eq : Completion.Hits f a xs ↔ Completion.Hits f b xs :=
        ⟨fun ⟨i,hi,e⟩ => ⟨i,hi,(same.mpr h).trans e⟩,
          fun ⟨i,hi,e⟩ => ⟨i,hi,h.trans e⟩⟩
      simp only [h,eq,true_or,ite_true]
    · simp only [h,false_or]
      split <;> split <;> rfl
  | trans _ _ ha hb => exact ha.trans hb

private theorem cycles_append {f : A → A} (xs ys : List A)
    (all : ∀ i, i ∈ ys) : cycles f (xs ++ ys) = cycles f ys := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hit : Completion.Hits f x (xs ++ ys) :=
      ⟨x,List.mem_append_right _ (all _),.refl⟩
    rw [List.cons_append,cycles,ite_eq_left hit,ih]

private def blocks (R : Lift.Perm A) (xs : List A) : List A :=
  xs.flatMap fun i => [i,R.f i,R.f (R.f i)]

private theorem allBlocks :
    cycles (cube R.f) (blocks R l.xs) = cycles (cube R.f) l.xs := by
  have all (x) : x ∈ blocks R l.xs :=
    List.mem_flatMap.mpr ⟨x,l.all x,List.mem_cons.mpr (.inl rfl)⟩
  exact (cycles_append l.xs _ all).symm.trans
    ((cycles_perm l (cubeInj R) List.perm_append_comm).trans (cycles_append _ _ l.all))

private theorem aligned {x y : A} (h : Reach R.f x y) :
    ∃ z ∈ [y,R.f y,R.f (R.f y)], Reach (cube R.f) x z := by
  obtain ⟨k,rfl⟩ := walk.mp h
  have ex : ∃ t, t ≤ 2 ∧ (k+t)%3 = 0 := by
    refine ⟨(3-k%3)%3,?_⟩
    rw [Nat.add_mod]
    have r : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
    rcases r with r | r | r <;> rw [r] <;> decide
  obtain ⟨t,ht,div⟩ := ex
  refine ⟨iter R.f t (iter R.f k x),?_,walk.mpr ⟨(k+t)/3,?_⟩⟩
  · have cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> simp [iter]
  · rw [cubeIter,show 3*((k+t)/3) = k+t by omega,iter_add]

include l in
private theorem blocks_hit {x y : A} (step : Reach R.f x y) (xs : List A) :
    Completion.Hits (cube R.f) y (blocks R xs) ↔ Completion.Hits R.f x xs := by
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hz
    obtain ⟨k,eq⟩ := walk.mp h
    rw [cubeIter] at eq
    have iz : Reach R.f i z := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact .refl
      · exact .step .refl
      · exact .step (.step .refl)
    exact ⟨i,hi,(step.trans (walk.mpr ⟨_,eq⟩)).trans (iz.symm l.xs l.all R.inj)⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨i,hi,ok⟩ := aligned R ((step.symm l.xs l.all R.inj).trans h)
    exact ⟨i,List.mem_flatMap.mpr ⟨z,hz,hi⟩,ok⟩

private theorem keep_hit {x : A} (div : cycleLength l R x % 3 = 0) (xs : List A) :
    Completion.Hits R.f x (xs.filter fun y => cycleLength l R y % 3 == 0) ↔
      Completion.Hits R.f x xs := by
  constructor
  · rintro ⟨y,hy,r⟩
    exact ⟨y,(List.mem_filter.mp hy).1,r⟩
  · rintro ⟨y,hy,r⟩
    exact ⟨y,List.mem_filter.mpr ⟨hy,beq_iff_eq.mpr ((constant l R r) ▸ div)⟩,r⟩

private theorem countBlocks (xs : List A) :
    cycles (cube R.f) (blocks R xs) = cycles R.f xs +
      2 * cycles R.f (xs.filter fun x => cycleLength l R x % 3 == 0) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step : Reach R.f x (R.f x) := .step .refl
    have one : Reach (cube R.f) x (R.f x) ↔ cycleLength l R x % 3 ≠ 0 :=
      linked l R x (i := 1) (.inl rfl)
    have two : Reach (cube R.f) x (R.f (R.f x)) ↔ cycleLength l R x % 3 ≠ 0 :=
      linked l R x (i := 2) (.inr rfl)
    have three : Reach (cube R.f) (R.f x) (R.f (R.f x)) ↔ cycleLength l R x % 3 ≠ 0 :=
      (linked l R (R.f x) (i := 1) (.inl rfl)).trans (by rw [constant l R step])
    rw [show blocks R (x::xs) = x :: R.f x :: R.f (R.f x) :: blocks R xs from rfl,
        List.filter_cons]
    simp only [cycles,Completion.hits_cons,one,two,three,
      blocks_hit l R (Reach.refl (x := x)) xs,blocks_hit l R step xs,blocks_hit l R step.step xs,
      beq_iff_eq]
    by_cases div : cycleLength l R x % 3 = 0
    · simp only [div,ne_eq,not_true_eq_false,false_or,ite_true,cycles,keep_hit l R div]
      split <;> omega
    · simp only [div,ne_eq,not_false_eq_true,true_or,ite_true,ite_false]
      split <;> omega

end Period

/-- Each represented orbit contributes once to the cycle count, with
two extra copies precisely at lengths divisible by three. -/
theorem cube_split (l : Lift.Cover A) (R : Lift.Perm A) :
    cycles (cube R.f) l.xs = cycles R.f l.xs + 2 * thirds l R :=
  (Period.allBlocks l R).symm.trans (Period.countBlocks l R l.xs)

theorem thirds_eq (l : Lift.Cover A) (R : Lift.Perm A) :
    thirds l R = (cycles (cube R.f) l.xs - cycles R.f l.xs) / 2 := by
  rw [cube_split]
  omega

#print axioms cycleLength_spec
#print axioms cube_split
#print axioms thirds_eq

end Bilinear
