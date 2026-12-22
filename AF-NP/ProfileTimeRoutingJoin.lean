import ProfileTimeRoutingPaths

/-! A bounded list scan with transpositions. This gives both the first
full relay and compatible choices at the two tracks of each string. -/
namespace Count.Profile.Routing.Runtime
open TreeTime Completion
open scoped Classical

variable {X A B : Type} {e : X → TreeTime.D}

noncomputable def join (i j : A → B) (g : B → B) (p : A) :=
  if Reach g (i p) (j p) then g else g ∘ swap (i p) (j p)

private theorem join_one (l : Lift.Cover B) (i j : A → B)
    {g : B → B} (hg : Bijective g) (p : A) :
    let t := join i j g p
    Bijective t ∧ (∀ u v, Reach g u v → Reach t u v) ∧ Reach t (i p) (j p) := by
  unfold join
  split
  · exact ⟨hg,fun _ _ h => h,by assumption⟩
  · rename_i h
    have link := joinSwap l.xs l.all hg h
    exact ⟨hg.comp (swapBij _ _),fun _ _ r => link.keep r,link.link⟩

theorem join_all (l : Lift.Cover B) (i j : A → B)
    {g : B → B} (hg : Bijective g) (xs : List A) :
    let t := xs.foldl (join i j) g
    Bijective t ∧ (∀ u v, Reach g u v → Reach t u v) ∧
      ∀ p ∈ xs, Reach t (i p) (j p) := by
  induction xs generalizing g with
  | nil => exact ⟨hg,fun _ _ r => r,by simp⟩
  | cons p xs ih =>
    obtain ⟨ok,keep,link⟩ := join_one l i j hg p
    obtain ⟨ok',keep',done⟩ := ih ok
    refine ⟨ok',fun _ _ r => keep' _ _ (keep _ _ r),?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact keep' _ _ link
    · exact done q hq

theorem join_time (s t : X → Space) (i j : ∀ x, (s x).A → (t x).A)
    (g : ∀ x, (t x).A → (t x).A) (hs : P e (fun x => (s x).code))
    (ht : P e (fun x => (t x).code))
    (hi : P e (fun x => (s x).tab fun a => (t x).k (i x a)))
    (hj : P e (fun x => (s x).tab fun a => (t x).k (j x a)))
    (hg : P e (fun x => (t x).fn (g x))) :
    P e (fun x => (t x).fn ((s x).l.xs.foldl (join (i x) (j x)) (g x))) := by
  refine P.fold (fun x => (s x).l.xs) (fun x => (s x).k.code) (fun x => (t x).fn)
    g (fun x => join (i x) (j x)) hs hg (P.cap t ht ht) (fun x => (t x).fn_size) ?_
  intro Y r d a f hd ha hf
  let u (y : Y) := i (r y) (a y)
  let v (y : Y) := j (r y) (a y)
  have hu := P.get (s ∘ r) (fun y b => (t (r y)).k (i (r y) b)) a (hi.pull r hd) ha
  have hv := P.get (s ∘ r) (fun y b => (t (r y)).k (j (r y) b)) a (hj.pull r hd) ha
  have links := P.reach (t ∘ r) f u v (ht.pull r hd) hf hu hv
  have swapped := P.afterSwap (t ∘ r) f u v (ht.pull r hd) hf hu hv
  refine (links.ite hf swapped).cast ?_
  intro y
  unfold join
  dsimp only [u,v]
  split <;> rfl

theorem full_time (s : X → Space) (p : ∀ x, (s x).A)
    (hs : P e (fun x => (s x).code)) (hp : P e (fun x => (s x).k (p x))) :
    ∃ σ : ∀ x, Lift.Perm (s x).A, P e (fun x => (s x).fn (σ x).f) ∧
      ∀ x, Full (σ x).f := by
  let i (x : X) (_ : (s x).A) := p x
  let f (x : X) := (s x).l.xs.foldl (join (i x) id) id
  have facts (x) := join_all (s x).l (i x) id Bijective.id (s x).l.xs
  have self := P.buildFn s (fun _ => id) hs (fun _ _ _ _ hi => hi)
  have hx := P.buildFn s i hs (fun r _ _ hd _ => hp.pull r hd)
  refine ⟨fun x => GraphSlots.asPerm (f x) (facts x).1,
    join_time s s i (fun _ => id) (fun _ => id) hs hs hx self self,?_⟩
  intro x a b
  have link (q : (s x).A) : Reach (f x) (p x) q := (facts x).2.2 q ((s x).l.all q)
  exact ((link a).symm _ (s x).l.all (facts x).1.1).trans (link b)


private theorem choices (path : A × Bool → A × Bool)
    (xs : List A) (old : A → Bool) :
    ∃ choice, xs.foldl (join (fun i => (i,false)) (fun i => (i,true)))
      (run path id old) = run path id choice := by
  induction xs generalizing old with
  | nil => exact ⟨old,rfl⟩
  | cons i xs ih =>
    rw [List.foldl_cons,join]
    split
    · exact ih old
    · have eq := flipString path id old i
      have agree (a b : A × Bool) (x y : DecidableEq (A × Bool)) :
          @swap _ x a b = @swap _ y a b := by rw [Subsingleton.elim x y]
      rw [agree _ _ _ (Classical.typeDecidableEq _)] at eq
      obtain ⟨b,hb⟩ := ih (fun j => if j = i then !old i else old j)
      rw [eq] at hb
      exact ⟨b,hb⟩

theorem tracks_time (s : X → Space) (path : ∀ x, Lift.Perm (s x).phases.A)
    (hs : P e (fun x => (s x).code))
    (hp : P e (fun x => (s x).phases.fn (path x).f)) :
    ∃ b : ∀ x, (s x).A → Bool, P e (fun x => (s x).flags (b x)) ∧
      ∀ x i, Reach (run (path x).f id (b x)) (i,false) (i,true) := by
  let t (x : X) := (s x).phases
  let left (x : X) (i : (s x).A) := (i,false)
  let right (x : X) (i : (s x).A) := (i,true)
  let f (x : X) := (s x).l.xs.foldl (join (left x) (right x)) (path x).f
  have shape (x) : ∃ b, f x = run (path x).f id b := by
    have eq : run (path x).f id (fun _ => false) = (path x).f := by
      funext i; simp [run]; rfl
    have h := choices (path x).f (s x).l.xs (fun _ => false)
    rw [eq] at h
    exact h
  let b (x) := Classical.choose (shape x)
  have read (x) : f x = run (path x).f id (b x) := Classical.choose_spec (shape x)
  refine ⟨b,?_,?_⟩
  · have side (c : Bool) : P e (fun x => (s x).tab fun i => (t x).k (i,c)) :=
      P.build s _ hs (fun _ _ _ _ hi => hi.pair (P.const _ (.bit c)))
    have hf := join_time s t left right (fun x => (path x).f)
      hs (P.phases s hs) (side false) (side true) hp
    refine P.build s (fun x i => .bit (b x i)) hs ?_
    intro Y r d i hd hi
    have v := P.atFn (t ∘ r) (fun y => f (r y)) (fun y => (i y,false))
      (hf.pull r hd) (hi.pair (P.const _ (.bit false)))
    have u := P.atFn (t ∘ r) (fun y => (path (r y)).f) (fun y => (i y,true))
      (hp.pull r hd) (hi.pair (P.const _ (.bit true)))
    refine (P.same (t ∘ r) (fun y => f (r y) (i y,false))
      (fun y => (path (r y)).f (i y,true)) v u).cast ?_
    intro y
    rw [read]
    unfold run
    simp only [id_eq,Bool.xor_false]
    cases b (r y) (i y)
    · apply truth_false
      intro same
      cases (path (r y)).inj same
    · exact truth_true rfl
  · intro x i
    have bij : Bijective (path x).f := ⟨(path x).inj,fun k => ⟨_,(path x).right k⟩⟩
    rw [← read]
    exact (join_all (t x).l (left x) (right x) bij (s x).l.xs).2.2 i ((s x).l.all i)

#print axioms full_time
#print axioms tracks_time
end Count.Profile.Routing.Runtime
