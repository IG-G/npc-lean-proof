import ProfileTimeRoutingBase

/-! Find the terminal port by a bounded reachability query on the open
table with absorbing terminals. No numeric indexing of sites is assumed. -/
namespace Count.Profile.Routing
open TreeTime Completion

namespace Runtime

variable {X A B : Type} {e : X → TreeTime.D}

def add (s t : Space) : Space :=
  ⟨_,s.k.sum t.k,GraphSAT.combine s.l t.l⟩

theorem add_time (s t : X → Space)
    (hs : P e (fun x => (s x).code)) (ht : P e (fun x => (t x).code)) :
    P e (fun x => (add (s x) (t x)).code) :=
  P.combine (fun x => (s x).k) (fun x => (t x).k)
    (fun x => (s x).l) (fun x => (t x).l) hs ht

private def absorb (f : A → A ⊕ B) : A ⊕ B → A ⊕ B :=
  Sum.elim f Sum.inr

private theorem to_exit {f : A → A ⊕ B} {i p} (w : Walk f i p) :
    Reach (absorb f) (.inl i) (.inr p) := by
  induction w with
  | @stop i p eq =>
    rw [← eq]
    exact .step .refl
  | @step i j p eq _ ih =>
    have h : Reach (absorb f) (.inl i) (.inl j) := by rw [← eq]; exact .step .refl
    exact h.trans ih

private theorem unique_exit {f : A → A ⊕ B} {i p q} (w : Walk f i p)
    (r : Reach (absorb f) (.inl i) (.inr q)) : p = q := by
  let ok : A ⊕ B → Prop := Sum.elim (fun j => Walk f j p) (fun k => p = k)
  have keep (j) (h : ok j) : ok (absorb f j) := by
    rcases j with j | k
    · change Walk f j p at h
      change ok (f j)
      cases h with
      | stop eq => rw [eq]; exact rfl
      | step eq t => rw [eq]; exact t
    · exact h
  have all {j} (v : Reach (absorb f) (.inl i) j) : ok j := by
    induction v with
    | refl => exact w
    | step _ ih => exact keep _ ih
  exact all r

variable (s t : X → Space)
  (f : ∀ x, (s x).A → (s x).A ⊕ (t x).A) (head : ∀ x, (t x).A → (s x).A)

private theorem absorbing (hs : P e (fun x => (s x).code))
    (ht : P e (fun x => (t x).code))
    (hf : P e (fun x => (s x).tab fun i => (add (s x) (t x)).k (f x i))) :
    P e (fun x => (add (s x) (t x)).fn (absorb (f x))) := by
  have point : P.Each e (fun x => (add (s x) (t x)).k)
      (fun x i => (add (s x) (t x)).k (absorb (f x) i)) := by
    apply P.Each.sum (fun x => (s x).k) (fun x => (t x).k)
    · apply P.Each.intro
      intro Y r d i hd hi
      exact P.get (s ∘ r) (fun y j => (add (s (r y)) (t (r y))).k (f (r y) j))
        i (hf.pull r hd) hi
    · apply P.Each.intro
      intro Y r d i hd hi
      exact hi.tag true
  exact P.buildFn (fun x => add (s x) (t x)) _ (add_time s t hs ht)
    (fun r _ i h => point.call r i h)

theorem path_time (r : ∀ x, Lift.Perm (t x).A)
    (walk : ∀ x p, Walk (f x) (head x p) ((r x).f p))
    (hs : P e (fun x => (s x).code)) (ht : P e (fun x => (t x).code))
    (hf : P e (fun x => (s x).tab fun i => (add (s x) (t x)).k (f x i)))
    (hh : P e (fun x => (t x).tab fun p => (s x).k (head x p))) :
    P e (fun x => (t x).fn (r x).f) := by
  let test (x : X) (p q : (t x).A) :=
    Reach (absorb (f x)) (.inl (head x p)) (.inr q)
  have space := add_time s t hs ht
  have fn := absorbing s t f hs ht hf
  refine P.buildFn t _ ht ?_
  intro Y k d p hd hp
  have start := P.get (t ∘ k) (fun y j => (s (k y)).k (head (k y) j)) p (hh.pull k hd) hp
  refine (P.pickTime (t ∘ k) p (fun y => test (k y) (p y)) (ht.pull k hd) hp ?_).cast ?_
  · intro Z j u q hu hq
    have old := hd.pull j hu
    exact P.reach (fun z => add (s (k (j z))) (t (k (j z))))
      (fun z => absorb (f (k (j z)))) (fun z => .inl (head (k (j z)) (p (j z))))
      (fun z => .inr (q z)) (space.pull (k ∘ j) old) (fn.pull (k ∘ j) old)
      ((start.pull j hu).tag false) (hq.tag true)
  · intro y
    have w := walk (k y) (p y)
    have h := pick_spec (t (k y)) (p y) (test (k y) (p y)) ⟨_,to_exit w⟩
    exact congrArg (t (k y)).k.code (unique_exit w h).symm

end Runtime
end Count.Profile.Routing
