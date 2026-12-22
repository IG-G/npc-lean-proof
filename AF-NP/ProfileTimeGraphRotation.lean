import ProfileTimeGraph
import RotationTime

/-! Scan the directed edges for equal endpoints. Each state of this
scan is a permutation on directed edges. Insert one opposite occurrence
between successive directed edges to obtain the alternating rotation. -/
namespace TreeTime.Graph
open GraphSlots Completion
open scoped Classical
variable {X : Type} {e : X → D}

private def dirSpace (a : Graph) : Space :=
  ⟨Directed a.E,a.edge.prod Key.bits,cross a.l bits⟩

private def value (a : Graph) (i : Directed a.E) := a.g i.1 i.2
private def dirEnd (a : Graph) (i : Directed a.E) := a.vert (a.value i)

private theorem occs (a : X → Graph) (h : P e (fun x => (a x).code)) :
    P e (fun x => (a x).dirSpace.code) :=
  P.cross _ _ _ _ h.fst (P.const _ _)

private theorem endpoint (a : X → Graph) (h : P e (fun x => (a x).code))
    (i : ∀ x, Directed (a x).E) (hi : P e (fun x => (a x).dirSpace.k (i x))) :
    P e (fun x => (a x).dirEnd (i x)) := by
  refine (P.lookup (fun x => (a x).occ) (fun x => (a x).os)
    (fun x j => (a x).vert (vertex (a x).g j)) (fun x => (i x,false)) h.snd
    (hi.pair (P.const e (.bit false)))).cast ?_
  intro x
  simp [dirEnd,value,vertex]

private noncomputable def advance (a : Graph) (t : RotationScan.State a.value)
    (p : Directed a.E × Directed a.E) :=
  RotationScan.consider (reachDec (cross a.l bits)) t p

private noncomputable def scan (a : Graph) :=
  RotationScan.scan (reachDec (cross a.l bits)) (cross a.l bits) a.value

private theorem same_swap {α : Type} (d d' : DecidableEq α) (i j : α) :
    @Completion.swap α d i j = @Completion.swap α d' i j := by
  rw [Subsingleton.elim d d']

private theorem one (a : X → Graph) (h : P e (fun x => (a x).code))
    (t : ∀ x, RotationScan.State (value (a x)))
    (p : ∀ x, Directed (a x).E × Directed (a x).E)
    (ht : P e (fun x => (a x).dirSpace.fn (t x).f))
    (hp : P e (fun x => (a x).dirSpace.sq.k (p x))) :
    P e (fun x => (a x).dirSpace.fn ((a x).advance (t x) (p x)).f) := by
  let i (x : X) := (p x).1
  let j (x : X) := (p x).2
  have move := P.afterSwap (dirSpace ∘ a) (fun x => (t x).f) i j (occs a h) ht hp.fst hp.snd
  have same := (endpoint a h i hp.fst).eq (endpoint a h j hp.snd)
  have joined : P e (fun x => truth (Reach (t x).f (i x) (j x))) :=
    P.reach (dirSpace ∘ a) (fun x => (t x).f) i j (occs a h) ht hp.fst hp.snd
  refine (same.cond (joined.ite ht move) ht).cast ?_
  intro x
  by_cases eq : value (a x) (i x) = value (a x) (j x)
  · by_cases old : Reach (t x).f (i x) (j x)
    · rw [ite_eq_left old]
      simp [dirEnd, advance, RotationScan.consider, ← show i x = (p x).1 from rfl,
        ← show j x = (p x).2 from rfl, eq, old]
    · rw [ite_eq_right old]
      simp [dirEnd, advance, RotationScan.consider, ← show i x = (p x).1 from rfl,
        ← show j x = (p x).2 from rfl, eq, old, RotationScan.exchange]
      exact congrArg (fun w => (a x).dirSpace.fn ((t x).f ∘ w)) (same_swap _ _ (i x) (j x))
  · have ne : (a x).dirEnd (i x) ≠ (a x).dirEnd (j x) :=
      fun q => eq ((a x).vert.inj q)
    simp [advance, RotationScan.consider, ← show i x = (p x).1 from rfl,
      ← show j x = (p x).2 from rfl, eq, ne]

private theorem uniform (a : X → Graph) (h : P e (fun x => (a x).code)) :
    P e (fun x => (a x).dirSpace.fn (a x).scan.f) := by
  let s := dirSpace ∘ a
  have hs := occs a h
  have start := P.buildFn s (fun _ => id) hs (fun _ _ _ _ hi => hi)
  refine P.fold (fun x => (s x).sq.l.xs) (fun x => (s x).sq.k.code)
    (fun x (t : RotationScan.State (value (a x))) => (s x).fn t.f)
    (fun _ => ⟨id,Bijective.id,fun _ => rfl⟩) (fun x => (a x).advance)
    (P.square s hs) start (P.cap s hs hs) (fun x t => (s x).fn_size t.f) ?_
  intro Y r u p t he hp ht
  exact one (a ∘ r) (h.pull r he) t p ht hp


open Count.Profile.Core

private theorem choose (a : Graph) :
    ∃ ρ : Rotation a.g, Alternates ρ.next ∧ ρ.next = proceed a.scan.f :=
  alternating_of_grouped a.g a.scan.f a.scan.bij a.scan.same
    (RotationScan.connected (reachDec (cross a.l bits)) (cross a.l bits) a.value)

private def occSpace (a : Graph) : Space := ⟨_,a.occ,a.os⟩

theorem alternating_time (a : X → Graph) (h : P e (fun x => (a x).code)) :
    ∃ ρ : ∀ x, Rotation (a x).g, (∀ x, Alternates (ρ x).next) ∧
      P e (fun x => (a x).rot (ρ x)) := by
  let ρ (x : X) := Classical.choose (choose (a x))
  have ok (x : X) := Classical.choose_spec (choose (a x))
  refine ⟨ρ,fun x => (ok x).1,?_⟩
  let s := occSpace ∘ a
  let n (x : X) := (ρ x).next
  let p (x : X) := (ρ x).prev
  have hs : P e (fun x => (s x).code) := occ_time a h
  have ht := uniform a h
  have hn : P e (fun x => (s x).fn (n x)) := by
    refine P.cast (a := fun x => (s x).fn (proceed (a x).scan.f)) ?_
      (fun x => congrArg (s x).fn (ok x).2.symm)
    refine P.buildFn s _ hs ?_
    intro Y r u i he hi
    have key : P u (fun y => (a (r y)).dirSpace.k (Count.Profile.Core.flip (i y).1)) :=
      hi.fst.fst.pair (P.bitNot hi.fst.snd)
    refine P.boolCases (v := fun y b => (a (r y)).occ
      (proceed (a (r y)).scan.f ((i y).1,b))) hi.snd ?_
    intro b
    cases b
    · exact key.pair (P.const _ (.bit true))
    · exact (P.atFn (dirSpace ∘ a ∘ r) (fun y => (a (r y)).scan.f)
        (fun y => Count.Profile.Core.flip (i y).1) (ht.pull r he) key).pair
        (P.const _ (.bit false))
  have hp := P.inverse s n p (fun x => (ρ x).left) (fun x => (ρ x).right) hn
  refine P.build s (fun x i => .pair ((s x).k (n x i)) ((s x).k (p x i))) hs ?_
  intro Y r u i he hi
  exact (P.atFn (s ∘ r) (fun y => n (r y)) i (hn.pull r he) hi).pair
    (P.atFn (s ∘ r) (fun y => p (r y)) i (hp.pull r he) hi)

#print axioms alternating_time
end TreeTime.Graph
