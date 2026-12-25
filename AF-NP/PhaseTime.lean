import RotationTime
import WireTime

/-!
Connect both phases at every end. The prepared matching gives one
unified orbit of selected representatives. A bounded left fold then
flips a string only if its two phase states are still disconnected.
-/
namespace TreeTime
open Completion
open scoped Classical

namespace Phase
variable {α : Type}

private def initial (path : α × Bool → α × Bool) (wire back : α → α)
    (take : α → Bool) (i : α) : Bool :=
  take (wire i) ^^ (path (back i, take (back i))).2

private noncomputable def advance (path : α × Bool → α × Bool) (wire : α → α)
    (short : α → Bool) (i : α) : α → Bool :=
  if Reach (run path wire short) (i,false) (i,true) then short
  else fun k => if k = i then !short i else short k

section
variable {path : α × Bool → α × Bool} {wire back : α → α} {take : α → Bool}

private theorem initial_ok (left : ∀ i, back (first path take i) = i)
    (full : Full (first path take ∘ wire)) :
    ∃ rep, Unified (run path wire (initial path wire back take)) rep := by
  let rep (i : α) := (path (back i,take (back i))).2
  have next (i : α) : run path wire (initial path wire back take) (i, rep i) =
      (first path take (wire i), rep (first path take (wire i))) := by
    simp [run,initial,rep,left]
    rfl
  refine ⟨rep,fun i j => ?_⟩
  have walk := full i j
  induction walk with
  | refl => exact .refl
  | @step k _ ih => exact next k ▸ ih.step

private theorem join_one (l : Lift.Cover α) (bp : Bijective path) (bw : Bijective wire)
    (short : α → Bool) (i : α) :
    let g := run path wire (advance path wire short i)
    (∀ a b, Reach (run path wire short) a b → Reach g a b) ∧
      Reach g (i,false) (i,true) := by
  unfold advance
  split
  · exact ⟨fun _ _ h => h, by assumption⟩
  · rename_i h
    have j := joinSwap _ (twoCover l.xs l.all) (runBij bp bw short) h
    rw [flipString]
    exact ⟨fun _ _ e => j.keep e,j.link⟩

private theorem join_list (l : Lift.Cover α) (bp : Bijective path) (bw : Bijective wire)
    (short : α → Bool) (xs : List α) :
    let g := run path wire (xs.foldl (advance path wire) short)
    (∀ a b, Reach (run path wire short) a b → Reach g a b) ∧
      ∀ i ∈ xs, Reach g (i,false) (i,true) := by
  induction xs generalizing short with
  | nil => exact ⟨fun _ _ h => h,by simp⟩
  | cons i xs ih =>
    obtain ⟨keep,link⟩ := join_one l bp bw short i
    obtain ⟨still,done⟩ := ih (advance path wire short i)
    refine ⟨fun a b h => still a b (keep a b h),?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact still _ _ link
    · exact done j hj

private theorem connected (l : Lift.Cover α) (bp : Bijective path) (bw : Bijective wire)
    (left : ∀ i, back (first path take i) = i) (full : Full (first path take ∘ wire)) :
    let t := l.xs.foldl (advance path wire) (initial path wire back take)
    Full (run path wire t) := by
  let t := l.xs.foldl (advance path wire) (initial path wire back take)
  obtain ⟨rep,unified⟩ := initial_ok left full
  obtain ⟨keep,all⟩ := join_list l bp bw (initial path wire back take) l.xs
  have same (i : α) (b c : Bool) : Reach (run path wire t) (i,b) (i,c) := by
    cases b <;> cases c
    · exact .refl
    · exact all i (l.all i)
    · exact (all i (l.all i)).symm _ (twoCover l.xs l.all) (runBij bp bw t).1
    · exact .refl
  change Full (run path wire t)
  rintro ⟨i,b⟩ ⟨j,c⟩
  exact (same i b _).trans ((keep _ _ (unified i j)).trans (same j _ c))

end

variable {X : Type} {e : X → D} (s : X → Space)
  (path : ∀ x, (s x).phases.A → (s x).phases.A)
  (wire : ∀ x, (s x).A → (s x).A)

private theorem readFlag (f : ∀ x, (s x).A → Bool) (i : ∀ x, (s x).A)
    (hf : P e (fun x => (s x).flags (f x))) (hi : P e (fun x => (s x).k (i x))) :
    P e (fun x => D.bit (f x (i x))) :=
  P.get s (fun x j => D.bit (f x j)) i hf hi

private theorem start (back : ∀ x, (s x).A → (s x).A)
    (take : ∀ x, (s x).A → Bool) (h : P e (fun x => (s x).code))
    (hp : P e (fun x => (s x).phases.fn (path x))) (hw : P e (fun x => (s x).fn (wire x)))
    (hb : P e (fun x => (s x).fn (back x))) (ht : P e (fun x => (s x).flags (take x))) :
    P e (fun x => (s x).flags (initial (path x) (wire x) (back x) (take x))) := by
  refine P.build s (fun x i => .bit (initial (path x) (wire x) (back x) (take x) i)) h ?_
  intro Y r u i he hi
  let index (y : Y) := back (r y) (i y)
  let t (y : Y) := take (r y)
  have old := P.atFn (s ∘ r) (fun y => wire (r y)) i (hw.pull r he) hi
  have a := readFlag (s ∘ r) t (fun y => wire (r y) (i y)) (ht.pull r he) old
  have orig := P.atFn (s ∘ r) (fun y => back (r y)) i (hb.pull r he) hi
  have b := readFlag (s ∘ r) t index (ht.pull r he) orig
  have c := P.atFn (fun y => (s (r y)).phases) (fun y => path (r y))
    (fun y => (index y,t y (index y))) (hp.pull r he) (orig.pair b)
  exact a.xorBit (b := fun y => (path (r y) (index y,t y (index y))).2) c.snd

private theorem phaseRun (short : ∀ x, (s x).A → Bool) (h : P e (fun x => (s x).code))
    (hp : P e (fun x => (s x).phases.fn (path x))) (hw : P e (fun x => (s x).fn (wire x)))
    (ht : P e (fun x => (s x).flags (short x))) :
    P e (fun x => (s x).phases.fn (run (path x) (wire x) (short x))) := by
  refine P.buildFn (fun x => (s x).phases) _ (P.phases s h) ?_
  intro Y r u p he hpair
  let i (y : Y) := (p y).1
  let b (y : Y) := (p y).2
  have next := P.atFn (s ∘ r) (fun y => wire (r y)) i (hw.pull r he) hpair.fst
  have phase := readFlag (s ∘ r) (fun y => short (r y)) i (ht.pull r he) hpair.fst
  exact P.atFn (fun y => (s (r y)).phases) (fun y => path (r y))
    (fun y => (wire (r y) (i y), short (r y) (i y) ^^ b y)) (hp.pull r he)
    (next.pair (phase.xorBit (b := b) hpair.snd))

private theorem changeAt (short : ∀ x, (s x).A → Bool) (i : ∀ x, (s x).A)
    (h : P e (fun x => (s x).code)) (ht : P e (fun x => (s x).flags (short x)))
    (hi : P e (fun x => (s x).k (i x))) :
    P e (fun x => (s x).flags (fun j => if j = i x then !short x (i x) else short x j)) := by
  refine P.build s (fun x j => .bit (if j = i x then !short x (i x) else short x j)) h ?_
  intro Y r u j he hj
  have same := P.same (s ∘ r) j (fun y => i (r y)) hj (hi.pull r he)
  have modified := (readFlag s short i ht hi).invBit.pull r he
  have old := readFlag (s ∘ r) (fun y => short (r y)) j (ht.pull r he) hj
  refine (same.ite modified old).cast ?_
  intro y
  split <;> rfl

private theorem one (short : ∀ x, (s x).A → Bool) (i : ∀ x, (s x).A)
    (h : P e (fun x => (s x).code)) (hp : P e (fun x => (s x).phases.fn (path x)))
    (hw : P e (fun x => (s x).fn (wire x)))
    (ht : P e (fun x => (s x).flags (short x))) (hi : P e (fun x => (s x).k (i x))) :
    P e (fun x => (s x).flags (advance (path x) (wire x) (short x) (i x))) := by
  have joined : P e (fun x => truth
      (Reach (run (path x) (wire x) (short x)) (i x,false) (i x,true))) :=
    P.reach (fun x => (s x).phases) (fun x => run (path x) (wire x) (short x))
      (fun x => (i x,false)) (fun x => (i x,true)) (P.phases s h)
      (phaseRun s path wire short h hp hw ht)
      (hi.pair (P.const e (.bit false))) (hi.pair (P.const e (.bit true)))
  refine (joined.ite ht (changeAt s short i h ht hi)).cast ?_
  intro x
  unfold advance
  split <;> rfl

end Phase

theorem phase_time {X : Type} {e : X → D} (s : X → Space)
    (path : ∀ x, (s x).phases.A → (s x).phases.A)
    (wire : ∀ x, (s x).A → (s x).A) (take : ∀ x, (s x).A → Bool)
    (bp : ∀ x, Bijective (path x)) (bw : ∀ x, Bijective (wire x))
    (bt : ∀ x, Bijective (first (path x) (take x)))
    (full : ∀ x, Full (first (path x) (take x) ∘ wire x))
    (h : P e (fun x => (s x).code)) (hp : P e (fun x => (s x).phases.fn (path x)))
    (hw : P e (fun x => (s x).fn (wire x))) (ht : P e (fun x => (s x).flags (take x))) :
    ∃ t : ∀ x, (s x).A → Bool, P e (fun x => (s x).flags (t x)) ∧
      ∀ x, Full (run (path x) (wire x) (t x)) := by
  let back (x : X) := Classical.choose (bt x).inverse
  have inv (x : X) := Classical.choose_spec (bt x).inverse
  have hb := P.inverse s (fun x => first (path x) (take x)) back
    (fun x => (inv x).1) (fun x => (inv x).2) (P.firstTime s path take h hp ht)
  let init (x : X) := Phase.initial (path x) (wire x) (back x) (take x)
  let next (x : X) := Phase.advance (path x) (wire x)
  refine ⟨fun x => (s x).l.xs.foldl (next x) (init x),?_,
    fun x => Phase.connected (s x).l (bp x) (bw x) (inv x).1 (full x)⟩
  refine P.fold (fun x => (s x).l.xs) (fun x => (s x).k.code)
    (fun x => (s x).flags) init next h (Phase.start s path wire back take h hp hw hb ht)
    (P.cap s h (P.const e (.bit true))) (fun x => (s x).flags_size) ?_
  intro Y r u i t he hi ht'
  exact Phase.one (s ∘ r) (fun y => path (r y)) (fun y => wire (r y)) t i
    (h.pull r he) (hp.pull r he) (hw.pull r he) ht' hi

#print axioms phase_time
end TreeTime
