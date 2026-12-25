import ReachTime
import CompletionTracks
/-! Finding the two full permutations with a fixed number of rounds.
Run the same bounded scan for each of the two spare orientations. One
scan has matching parity. No numerical parity oracle is used. -/
namespace TreeTime
open Completion
open scoped Classical
noncomputable section

def pick (s : Space) (fallback : s.A) (test : s.A → Prop) : s.A :=
  (s.l.xs.filter (fun i => decide (test i))).headD fallback

theorem pick_spec (s : Space) (fallback : s.A) (test : s.A → Prop)
    (h : ∃ i, test i) : test (pick s fallback test) := by
  obtain ⟨i,hi⟩ := h
  have mem : i ∈ s.l.xs.filter (fun j => decide (test j)) := List.mem_filter.mpr ⟨s.l.all i,decide_eq_true hi⟩
  have got : pick s fallback test ∈ s.l.xs.filter (fun j => decide (test j)) := by
    unfold pick
    cases t : s.l.xs.filter (fun j => decide (test j)) with
    | nil => rw [t] at mem; contradiction
    | cons => exact .head _
  exact of_decide_eq_true (List.mem_filter.mp got).2

variable {X : Type} {e : X → D}

namespace P
variable (s : X → Space)
theorem pickTime (a : ∀ x, (s x).A) (test : ∀ x, (s x).A → Prop)
    (h : P e (fun x => (s x).code)) (ha : P e (fun x => (s x).k (a x)))
    (body : ∀ {Y : Type} (r : Y → X) (u : Y → D) (i : ∀ y, (s (r y)).A),
      P u (fun y => e (r y)) → P u (fun y => (s (r y)).k (i y)) →
      P u (fun y => truth (test (r y) (i y)))) :
    P e (fun x => (s x).k (pick (s x) (a x) (test x))) := by
  have filtered : P e (fun x => (s x).k.pack
      ((s x).l.xs.filter (fun i => decide (test x i)))) := by
    refine (P.flatMap (fun x => (s x).l.xs) (fun x => (s x).k.code)
      (fun x i => if test x i then [(s x).k i] else []) h ?_).cast ?_
    · intro Y r u i hu hi
      refine ((body r u i hu hi).ite (hi.pair (P.const u .nil)) (P.const u .nil)).cast ?_
      intro y; by_cases t : test (r y) (i y) <;> simp [t]
    · intro x
      unfold Key.pack
      apply congrArg D.list
      induction (s x).l.xs with
      | nil => rfl
      | cons i l ih => by_cases t : test x i <;> simp [t,ih]
  refine ((filtered.eq (P.const e .nil)).cond ha filtered.fst).cast ?_
  intro x
  unfold pick Key.pack
  cases (s x).l.xs.filter (fun i => decide (test x i)) <;> simp

theorem compose (f g : ∀ x, (s x).A → (s x).A)
    (h : P e (fun x => (s x).code)) (hf : P e (fun x => (s x).fn (f x)))
    (hg : P e (fun x => (s x).fn (g x))) : P e (fun x => (s x).fn (f x ∘ g x)) := by
  refine P.buildFn s _ h ?_
  intro Y r u i hu hi
  exact P.atFn (s ∘ r) (fun y => f (r y)) (fun y => g (r y) (i y)) (hf.pull r hu)
    (P.atFn (s ∘ r) (fun y => g (r y)) i (hg.pull r hu) hi)

theorem swapFn (i j : ∀ x, (s x).A) (h : P e (fun x => (s x).code))
    (hi : P e (fun x => (s x).k (i x))) (hj : P e (fun x => (s x).k (j x))) :
    P e (fun x => (s x).fn (Completion.swap (i x) (j x))) := by
  refine P.buildFn s _ h ?_
  intro Y r u k hu hk
  exact P.swap (s ∘ r) (fun y => i (r y)) (fun y => j (r y)) k
    (hi.pull r hu) (hj.pull r hu) hk
theorem firstTime (path : ∀ x, (s x).phases.A → (s x).phases.A)
    (take : ∀ x, (s x).A → Bool) (h : P e (fun x => (s x).code))
    (hp : P e (fun x => (s x).phases.fn (path x)))
    (ht : P e (fun x => (s x).flags (take x))) :
    P e (fun x => (s x).fn (first (path x) (take x))) := by
  refine P.buildFn s _ h ?_
  intro Y r u i hu hi
  have t := P.get (s ∘ r) (fun y j => D.bit (take (r y) j)) i (ht.pull r hu) hi
  exact (P.atFn (fun y => (s (r y)).phases) (fun y => path (r y))
    (fun y => (i y,take (r y) (i y))) (hp.pull r hu) (hi.pair t)).fst
end P

namespace Wire
variable (s : Space) (a : s.A)
def usable (v w : s.A → s.A) (ij : s.A × s.A) :=
  ij.1 ≠ ij.2 ∧ (Full v ∨ ¬Reach v ij.1 ij.2) ∧ (Full w ∨ ¬Reach w ij.1 ij.2)

def candidate (v w : s.A → s.A) :=
  pick s.sq (a,a) (usable s v w)

def step (u v : s.A → s.A) :=
  let p := candidate s a v (u ∘ v)
  if Full v ∧ Full (u ∘ v) then v else v ∘ swap p.1 p.2

def scan (u : s.A → s.A) :=
  (a :: s.l.xs).foldl (fun v _ => step s a u v) id

private theorem fixed (u v : s.A → s.A) (h : Full v ∧ Full (u ∘ v)) (l : List s.A) :
    l.foldl (fun w _ => step s a u w) v = v := by
  induction l with
  | nil => rfl
  | cons _ l ih => rw [List.foldl_cons,show step s a u v = v by simp [step,h],ih]

private theorem iter (u : s.A → s.A) (hu : Bijective u) (l : List s.A)
    (v : s.A → s.A) (hv : Bijective v)
    (parity : cycles v s.l.xs % 2 = cycles (u ∘ v) s.l.xs % 2)
    (lt : max (cycles v s.l.xs) (cycles (u ∘ v) s.l.xs) < l.length) :
    let w := l.foldl (fun w _ => step s a u w) v
    Bijective w ∧ Full w ∧ Full (u ∘ w) := by
  induction l generalizing v with
  | nil => exact False.elim (Nat.not_lt_zero _ lt)
  | cons i l ih =>
    rw [List.length_cons] at lt
    by_cases both : Full v ∧ Full (u ∘ v)
    · rw [fixed s a u v both]
      exact ⟨hv,both⟩
    let p := candidate s a v (u ∘ v)
    have h := hu.comp hv
    have ok : usable s v (u ∘ v) p := by
      apply pick_spec
      obtain ⟨i,j,hij⟩ := commonPair s.l.xs s.l.all hv h both
      exact ⟨(i,j),hij⟩
    have ab : p.1 ≠ p.2 := ok.1
    have d := descend s.l.xs s.l.all hv h both parity ab ok.2.1
    have r := descend s.l.xs s.l.all h hv (fun k => both k.symm) parity.symm ab ok.2.2
    rw [List.foldl_cons,show step s a u v = v ∘ swap p.1 p.2 by simp [step,both,p]]
    refine ih _ (hv.comp (swapBij _ _)) ?_ ?_
    · change cycles (v ∘ swap p.1 p.2) s.l.xs % 2 = cycles ((u ∘ v) ∘ swap p.1 p.2) s.l.xs % 2
      have := swapDelta s.l.xs s.l.all hv ab
      have := swapDelta s.l.xs s.l.all h ab
      omega
    · change max (cycles (v ∘ swap p.1 p.2) s.l.xs)
        (cycles ((u ∘ v) ∘ swap p.1 p.2) s.l.xs) < l.length
      omega

private theorem enough (u : s.A → s.A) (hu : Bijective u) (he : Even s.l.xs u) :
    Bijective (scan s a u) ∧ Full (scan s a u) ∧ Full (u ∘ scan s a u) := by
  have bound (f : s.A → s.A) (l : List s.A) : cycles f l ≤ l.length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih => rw [cycles,List.length_cons]; split <;> omega
  apply iter s a u hu _ id Bijective.id (Eq.symm he)
  rw [List.length_cons]
  have := bound id s.l.xs
  have := bound (u ∘ id) s.l.xs
  omega

def select (b : s.A) (u : s.A → s.A) :=
  let v := scan s a u
  if Full v ∧ Full (u ∘ v) then v else scan s a (u ∘ swap a b)

theorem sound (b : s.A) (ne : a ≠ b) (u : s.A → s.A) (hu : Bijective u) :
    let w := select s a b u
    Bijective w ∧ Full w ∧ (Full (u ∘ w) ∨ Full ((u ∘ swap a b) ∘ w)) := by
  let v := scan s a u
  by_cases ok : Full v ∧ Full (u ∘ v)
  · have inj (l : List s.A) (w : s.A → s.A) (hw : Bijective w) :
        Bijective (l.foldl (fun x _ => step s a u x) w) := by
      induction l generalizing w with
      | nil => exact hw
      | cons i l ih =>
        rw [List.foldl_cons]
        apply ih
        unfold step; dsimp; split
        · exact hw
        · exact hw.comp (swapBij _ _)
    have eq : select s a b u = v := ite_eq_left ok
    rw [eq]
    exact ⟨inj _ _ Bijective.id,ok.1,.inl ok.2⟩
  · have neven : ¬ Even s.l.xs u := fun h => ok (enough s a u hu h).2
    have other : Even s.l.xs (u ∘ swap a b) := by
      have d := swapDelta s.l.xs s.l.all hu ne
      unfold Even at *
      omega
    have eq : select s a b u = scan s a (u ∘ swap a b) := ite_eq_right ok
    rw [eq]
    obtain ⟨bij,full,alt⟩ := enough s a _ (hu.comp (swapBij a b)) other
    exact ⟨bij,full,.inr alt⟩
end Wire
namespace P
variable (s : X → Space) (a : ∀ x, (s x).A)

theorem candidate (v w : ∀ x, (s x).A → (s x).A)
    (h : P e (fun x => (s x).code)) (ha : P e (fun x => (s x).k (a x)))
    (hv : P e (fun x => (s x).fn (v x))) (hw : P e (fun x => (s x).fn (w x))) :
    P e (fun x => (s x).sq.k (Wire.candidate (s x) (a x) (v x) (w x))) := by
  refine P.pickTime (fun x => (s x).sq) (fun x => (a x,a x))
    (fun x => Wire.usable (s x) (v x) (w x)) (h.square s) (ha.pair ha) ?_
  intro Y r u p hu hp
  let i (y : Y) := (p y).1
  let j (y : Y) := (p y).2
  have one := P.reach (s ∘ r) (fun y => v (r y)) i j (h.pull r hu) (hv.pull r hu) hp.fst hp.snd
  have two := P.reach (s ∘ r) (fun y => w (r y)) i j (h.pull r hu) (hw.pull r hu) hp.fst hp.snd
  exact (P.same (s ∘ r) i j hp.fst hp.snd).neg.conj
    ((((P.full s v h hv).pull r hu).disj one.neg).conj
      (((P.full s w h hw).pull r hu).disj two.neg))

theorem wireStep (u v : ∀ x, (s x).A → (s x).A)
    (h : P e (fun x => (s x).code)) (ha : P e (fun x => (s x).k (a x)))
    (hu : P e (fun x => (s x).fn (u x))) (hv : P e (fun x => (s x).fn (v x))) :
    P e (fun x => (s x).fn (Wire.step (s x) (a x) (u x) (v x))) := by
  let w (x) := u x ∘ v x
  let ij (x) := Wire.candidate (s x) (a x) (v x) (w x)
  have hw := P.compose s u v h hu hv
  have hp := P.candidate s a v w h ha hv hw
  have sw := P.swapFn s (fun x => (ij x).1) (fun x => (ij x).2) h hp.fst hp.snd
  have change := P.compose s v (fun x => Completion.swap (ij x).1 (ij x).2) h hv sw
  refine (((P.full s v h hv).conj (P.full s w h hw)).ite hv change).cast ?_
  intro x
  unfold Wire.step
  dsimp only [w,ij]
  split <;> rfl

theorem scan (u : ∀ x, (s x).A → (s x).A)
    (h : P e (fun x => (s x).code)) (ha : P e (fun x => (s x).k (a x)))
    (hu : P e (fun x => (s x).fn (u x))) :
    P e (fun x => (s x).fn (Wire.scan (s x) (a x) (u x))) := by
  have hi := P.buildFn s (fun _ => id) h (fun _ _ _ _ hi => hi)
  refine P.fold (fun x => a x :: (s x).l.xs) (fun x => (s x).k.code) (fun x => (s x).fn)
    (fun _ => id) (fun x v _ => Wire.step (s x) (a x) (u x) v)
    (ha.pair h) hi (P.cap s h h) (fun x => (s x).fn_size) ?_
  intro Y r d i v hd hv hst
  exact P.wireStep (s ∘ r) (fun y => a (r y)) (fun y => u (r y)) v
    (h.pull r hd) (ha.pull r hd) (hu.pull r hd) hst

theorem wire (b : ∀ x, (s x).A) (u : ∀ x, (s x).A → (s x).A)
    (h : P e (fun x => (s x).code)) (ha : P e (fun x => (s x).k (a x)))
    (hb : P e (fun x => (s x).k (b x))) (hu : P e (fun x => (s x).fn (u x))) :
    P e (fun x => (s x).fn (Wire.select (s x) (a x) (b x) (u x))) := by
  let v (x) := Wire.scan (s x) (a x) (u x)
  have hv := P.scan s a u h ha hu
  have good := (P.full s v h hv).conj (P.full s (fun x => u x ∘ v x) h (P.compose s u v h hu hv))
  have alt := P.compose s u (fun x => Completion.swap (a x) (b x)) h hu (P.swapFn s a b h ha hb)
  refine (good.ite hv (P.scan s a (fun x => u x ∘ Completion.swap (a x) (b x)) h ha alt)).cast ?_
  intro x
  unfold Wire.select
  dsimp only [v]
  split <;> rfl

#print axioms wire
#print axioms Wire.sound
end P
end
end TreeTime
