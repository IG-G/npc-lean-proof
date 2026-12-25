import WireTime
import RotationTime

/-! Uniform orientation of the alternating product and the spare pair. -/
namespace TreeTime
open Completion
open scoped Classical
noncomputable section
variable {X : Type} {e : X → D} (s : X → Space)

theorem flipTime (h : P e (fun x => (s x).code)) :
    P e (fun x => (s x).phases.fn Completion.flip) := by
  refine P.buildFn (fun x => (s x).phases) (fun _ => Completion.flip) (h.phases s) ?_
  intro Y r d i hd hi
  have b : P d (fun y => D.bit (i y).2) := hi.snd
  exact hi.fst.pair b.invBit

/-- Order each component by the first label in its two product orbits.
Use one common fallback per input, so equal cells select equal labels. -/
theorem match_time (path : ∀ x, (s x).phases.A → (s x).phases.A) (a : ∀ x, (s x).A)
    (bp : ∀ x, Bijective (path x)) (h : P e (fun x => (s x).code))
    (hp : P e (fun x => (s x).phases.fn (path x))) (ha : P e (fun x => (s x).k (a x))) :
    ∃ take : ∀ x, (s x).A → Bool, P e (fun x => (s x).flags (take x)) ∧
      ∀ x, Bijective (first (path x) (take x)) := by
  let t (x : X) := (s x).phases
  let inv (x : X) := Classical.choose (bp x).inverse
  have left (x : X) := (Classical.choose_spec (bp x).inverse).1
  have right (x : X) := (Classical.choose_spec (bp x).inverse).2
  have hinv := P.inverse t path inv left right hp
  have ht := h.phases s
  have hf := flipTime s h
  let j (x : X) := inv x ∘ (Completion.flip ∘ path x)
  let f (x : X) := Completion.flip ∘ j x
  have hj : P e (fun x => (t x).fn (j x)) :=
    P.compose t inv (fun x => Completion.flip ∘ path x) ht hinv
      (P.compose t (fun _ => Completion.flip) path ht hf hp)
  have hy : P e (fun x => (t x).fn (f x)) := P.compose t (fun _ => Completion.flip) j ht hf hj
  let root (x : X) := (a x,false)
  let rep (x : X) (i : (t x).A) := pick (t x) (root x) (cell Completion.flip (j x) i)
  have hm : P e (fun x => (t x).fn (rep x)) := by
    refine P.buildFn t rep ht ?_
    intro Y r u i hu hi
    have rootP : P u (fun y => (t (r y)).k (root (r y))) :=
      (ha.pull r hu).pair (P.const u (.bit false))
    have flipI := P.atFn (t ∘ r) (fun _ => Completion.flip) i (hf.pull r hu) hi
    refine P.pickTime (t ∘ r) (fun y => root (r y))
      (fun y => cell Completion.flip (j (r y)) (i y)) (ht.pull r hu) rootP ?_
    intro Z w d k hd hk
    have hop := (ht.pull r hu).pull w hd
    have hyp := (hy.pull r hu).pull w hd
    exact (P.reach (t ∘ r ∘ w) (fun z => f (r (w z))) (fun z => i (w z)) k
      hop hyp (hi.pull w hd) hk).disj
      (P.reach (t ∘ r ∘ w) (fun z => f (r (w z))) (fun z => Completion.flip (i (w z))) k
        hop hyp (flipI.pull w hd) hk)
  let cond (x : X) (i : (t x).A) := Reach (f x) i (rep x i)
  let take (x : X) (i : (s x).A) := if cond x (i,false) then false else true
  refine ⟨take, P.build s (fun x i => .bit (take x i)) h ?_, ?_⟩
  · intro Y r d i hd hi
    let at0 (y : Y) := (i y,false)
    have h0 : P d (fun y => (t (r y)).k (at0 y)) := hi.pair (P.const d (.bit false))
    have hr := P.atFn (t ∘ r) (fun y => rep (r y)) at0 (hm.pull r hd) h0
    have hr0 := P.reach (t ∘ r) (fun y => f (r y)) at0 (fun y => rep (r y) (at0 y))
      (ht.pull r hd) (hy.pull r hd) h0 hr
    refine (hr0.ite (P.const d (.bit false)) (P.const d (.bit true))).cast ?_
    intro y
    change (if cond (r y) (i y,false) then _ else _) = _
    unfold take
    split <;> rfl
  · intro x
    have ht' : Pairing (j x) := endPair (left x) (right x)
    have m := orientation (t x).l.xs (t x).l.all flipPair ht' (rep x)
      (fun i => pick_spec _ _ _ ⟨i,.inl .refl⟩)
      (fun {i j} heq => congrArg (pick (t x) (root x)) heq)
    exact (chooseMatching (s x).l.xs (s x).l.all (bp x) (left x) (cond x) m.1 m.2).property

#print axioms match_time
/-- The selected wire may require the other choice on the spare pair. -/
theorem align_time (path : ∀ x, (s x).phases.A → (s x).phases.A) (a b : ∀ x, (s x).A)
    (bp : ∀ x, Bijective (path x)) (ne : ∀ x, a x ≠ b x)
    (h1 : ∀ x, path x (a x,false) = (b x,false))
    (h2 : ∀ x, path x (b x,false) = (a x,false))
    (h3 : ∀ x, path x (a x,true) = (a x,true))
    (h4 : ∀ x, path x (b x,true) = (b x,true))
    (h : P e (fun x => (s x).code)) (hp : P e (fun x => (s x).phases.fn (path x)))
    (ha : P e (fun x => (s x).k (a x))) (hb : P e (fun x => (s x).k (b x))) :
    ∃ (wire : ∀ x, (s x).A → (s x).A) (take : ∀ x, (s x).A → Bool),
      P e (fun x => (s x).fn (wire x)) ∧ P e (fun x => (s x).flags (take x)) ∧
      ∀ x, Bijective (wire x) ∧ Full (wire x) ∧ Bijective (first (path x) (take x)) ∧
        Full (first (path x) (take x) ∘ wire x) := by
  obtain ⟨pick0,h0,b0⟩ := match_time s path a bp h hp ha
  let u (x) := first (path x) (pick0 x)
  let w (x) := Wire.select (s x) (a x) (b x) (u x)
  have hu := P.firstTime s path pick0 h hp h0
  have hw := P.wire s a b u h ha hb hu
  let ok (x) := Full (u x ∘ w x)
  have hok : P e (fun x => truth (ok x)) :=
    P.full s _ h (P.compose s u w h hu hw)
  let other (x : X) (i : (s x).A) :=
    if i = a x ∨ i = b x then !pick0 x i else pick0 x i
  have ho : P e (fun x => (s x).flags (other x)) := by
    refine P.build s (fun x i => .bit (other x i)) h ?_
    intro Y r d i hd hi
    have test := (P.same (s ∘ r) i (fun y => a (r y)) hi (ha.pull r hd)).disj
      (P.same (s ∘ r) i (fun y => b (r y)) hi (hb.pull r hd))
    have value := P.get (s ∘ r) (fun y j => D.bit (pick0 (r y) j)) i (h0.pull r hd) hi
    refine (test.ite value.invBit value).cast ?_
    intro y; unfold other; split <;> rfl
  let take (x : X) := if ok x then pick0 x else other x
  refine ⟨w,take,hw,(hok.ite h0 ho).cast ?_,?_⟩
  · intro x; unfold take; split <;> rfl
  · intro x
    obtain ⟨bw,fw,good⟩ := Wire.sound (s x) (a x) (b x) (ne x) (u x) (b0 x)
    refine ⟨bw,fw,?_⟩
    by_cases h : ok x
    · rw [show take x = pick0 x by simp [take,h]]
      exact ⟨b0 x,h⟩
    · have shift : first (path x) (other x) = u x ∘ swap (a x) (b x) :=
        (toggle (ne x) (h1 x) (h2 x) (h3 x) (h4 x) (b0 x)).property
      rw [show take x = other x by simp [take,h],shift]
      exact ⟨(b0 x).comp (swapBij _ _),good.resolve_left h⟩

#print axioms align_time
end
end TreeTime
