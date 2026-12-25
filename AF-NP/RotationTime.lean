import ReachTime
import GraphInput
import SelectRotation

/-!
Rotate occurrences by scanning ordered pairs once. The only state is
the current permutation table. A table containing a copy of the complete
key list in each row bounds the size throughout the scan.
-/
namespace TreeTime
open GraphSlots Completion
open scoped Classical

variable {X : Type} {e : X → D}

namespace P

/-- Interchange the two columns, then read the result in the original order. -/
theorem inverse (s : X → Space) (f g : ∀ x, (s x).A → (s x).A)
    (left : ∀ x i, g x (f x i) = i) (right : ∀ x i, f x (g x i) = i)
    (hf : P e (fun x => (s x).fn (f x))) :
    P e (fun x => (s x).fn (g x)) := by
  let k (x : X) : Key (s x).A :=
    ⟨fun i => (s x).k (f x i),fun {i j} h => by
      have t := congrArg (g x) ((s x).k.inj h)
      simpa only [left] using t⟩
  have keys := P.keys (fun x => (s x).k) (fun x => (s x).l) (fun x => (k x).code) hf
  have mirror := P.map (fun x => (s x).l.xs)
    (fun x i => .pair ((s x).k i) (k x i)) (fun x i => .pair (k x i) ((s x).k i))
    hf (fun _ _ _ _ h => h.snd.pair h.fst)
  refine buildFn s g keys ?_
  intro Y r u i he hi
  refine lookup (fun y => k (r y)) (fun y => (s (r y)).l) (fun y => (s (r y)).k.code)
    (fun y => g (r y) (i y)) (mirror.pull r he) ?_
  exact hi.cast (fun y => by simp only [k,right])

theorem afterSwap (s : X → Space) (f : ∀ x, (s x).A → (s x).A) (i j : ∀ x, (s x).A)
    (h : P e (fun x => (s x).code)) (hf : P e (fun x => (s x).fn (f x)))
    (hi : P e (fun x => (s x).k (i x))) (hj : P e (fun x => (s x).k (j x))) :
    P e (fun x => (s x).fn (f x ∘ Completion.swap (i x) (j x))) := by
  refine buildFn s _ h ?_
  intro Y r u k he hk
  exact atFn (s ∘ r) (fun y => f (r y)) (fun y => Completion.swap (i (r y)) (j (r y)) (k y))
    (hf.pull r he) (swap (s ∘ r) (fun y => i (r y)) (fun y => j (r y)) k
      (hi.pull r he) (hj.pull r he) hk)

end P

namespace Graph

private def osSpace (a : Graph) : Space := ⟨_, a.occ, a.os⟩

private def ends (a : Graph) (i : Occ a.E) := a.vert (vertex a.g i)

private theorem occs (a : X → Graph) (h : P e (fun x => (a x).code)) :
    P e (fun x => (a x).osSpace.code) :=
  P.keys (fun x => (a x).occ) (fun x => (a x).os) (fun x => (a x).ends) h.snd

private theorem endpoint (a : X → Graph) (h : P e (fun x => (a x).code))
    (i : ∀ x, Occ (a x).E) (hi : P e (fun x => (a x).occ (i x))) :
    P e (fun x => (a x).ends (i x)) :=
  P.lookup (fun x => (a x).occ) (fun x => (a x).os) (fun x => (a x).ends) i h.snd hi

private noncomputable def advance (a : Graph) (t : RotationScan.State (vertex a.g))
    (p : Occ a.E × Occ a.E) :=
  RotationScan.consider (reachDec a.os) t p

private noncomputable def chosen (a : Graph) := chooseRotation a.g a.l

private noncomputable def scan (a : Graph) :=
  RotationScan.scan (reachDec a.os) a.os (vertex a.g)

private theorem scan_eq (a : Graph) : a.chosen.next = a.scan.f :=
  tabulate_eq a.os a.scan.f

private theorem record (a : X → Graph) (h : P e (fun x => (a x).code))
    (ht : P e (fun x => (a x).osSpace.fn (a x).scan.f)) :
    P e (fun x => (a x).rot (a x).chosen) := by
  let s := osSpace ∘ a
  let n (x : X) := (a x).chosen.next
  let p (x : X) := (a x).chosen.prev
  have hn : P e (fun x => (s x).fn (n x)) :=
    ht.cast (fun x => congrArg (s x).fn (scan_eq (a x)).symm)
  have hp := P.inverse s n p (fun x => (a x).chosen.left) (fun x => (a x).chosen.right) hn
  refine P.build s (fun x i => .pair ((s x).k (n x i)) ((s x).k (p x i))) (occs a h) ?_
  intro Y r u i he hi
  exact (P.atFn (s ∘ r) (fun y => n (r y)) i (hn.pull r he) hi).pair
    (P.atFn (s ∘ r) (fun y => p (r y)) i (hp.pull r he) hi)

private theorem same_swap {α : Type} (d d' : DecidableEq α) (i j : α) :
    @Completion.swap α d i j = @Completion.swap α d' i j := by
  rw [Subsingleton.elim d d']

private theorem one (a : X → Graph) (h : P e (fun x => (a x).code))
    (t : ∀ x, RotationScan.State (vertex (a x).g))
    (p : ∀ x, Occ (a x).E × Occ (a x).E)
    (ht : P e (fun x => (a x).osSpace.fn (t x).f))
    (hp : P e (fun x => (a x).osSpace.sq.k (p x))) :
    P e (fun x => (a x).osSpace.fn ((a x).advance (t x) (p x)).f) := by
  let i (x : X) := (p x).1
  let j (x : X) := (p x).2
  have move := P.afterSwap (osSpace ∘ a) (fun x => (t x).f) i j (occs a h) ht hp.fst hp.snd
  have same := (endpoint a h i hp.fst).eq (endpoint a h j hp.snd)
  have joined : P e (fun x => truth (Reach (t x).f (i x) (j x))) :=
    P.reach (osSpace ∘ a) (fun x => (t x).f) i j (occs a h) ht hp.fst hp.snd
  refine (same.cond (joined.ite ht move) ht).cast ?_
  intro x
  by_cases eq : vertex (a x).g (i x) = vertex (a x).g (j x)
  · by_cases old : Reach (t x).f (i x) (j x)
    · rw [ite_eq_left old]
      simp [ends, advance, RotationScan.consider, ← show i x = (p x).1 from rfl,
        ← show j x = (p x).2 from rfl, eq, old]
    · rw [ite_eq_right old]
      simp [ends, advance, RotationScan.consider, ← show i x = (p x).1 from rfl,
        ← show j x = (p x).2 from rfl, eq, old, RotationScan.exchange]
      exact congrArg (fun w => (a x).osSpace.fn ((t x).f ∘ w)) (same_swap _ _ (i x) (j x))
  · have ne : (a x).ends (i x) ≠ (a x).ends (j x) :=
      fun q => eq ((a x).vert.inj q)
    simp [advance, RotationScan.consider, ← show i x = (p x).1 from rfl,
      ← show j x = (p x).2 from rfl, eq, ne]

private theorem uniform (a : X → Graph) (h : P e (fun x => (a x).code)) :
    P e (fun x => (a x).osSpace.fn (a x).scan.f) := by
  let s := osSpace ∘ a
  have hs := occs a h
  have start := P.buildFn s (fun _ => id) hs (fun _ _ _ _ hi => hi)
  refine P.fold (fun x => (s x).sq.l.xs) (fun x => (s x).sq.k.code)
    (fun x (t : RotationScan.State (vertex (a x).g)) => (s x).fn t.f)
    (fun _ => ⟨id,Bijective.id,fun _ => rfl⟩) (fun x => (a x).advance)
    (P.square s hs) start (P.cap s hs hs) (fun x t => (s x).fn_size t.f) ?_
  intro Y r u p t he hp ht
  exact one (a ∘ r) (h.pull r he) t p ht hp

end Graph

theorem rotation_time (a : X → Graph) (h : P e (fun x => (a x).code)) :
    ∃ r : ∀ x, GraphSlots.Rotation (a x).g, P e (fun x => (a x).rot (r x)) :=
  ⟨fun x => (a x).chosen,Graph.record a h (Graph.uniform a h)⟩

#print axioms P.inverse
#print axioms rotation_time
end TreeTime
