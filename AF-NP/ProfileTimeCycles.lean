import ProfileTimeArithmetic

/-! A bounded fold over actual prefixes and uniform cycle counting. -/
namespace TreeTime.P
open Completion
open scoped Classical
variable {X : Type} {e : X → D}

theorem foldPrefix {A S : X → Type} (l : ∀ x, List (A x)) (enc : ∀ x, A x → D)
    (state : ∀ x, S x → D) (start : ∀ x, S x) (next : ∀ x, S x → A x → S x)
    {cap : X → D} (h : P e (fun x => D.list ((l x).map (enc x))))
    (init : P e (fun x => state x (start x))) (bound : P e cap)
    (limit : ∀ x pre post, pre ++ post = l x →
      (state x (pre.foldl (next x) (start x))).size ≤ (cap x).size)
    (body : ∀ {Y : Type} (r : Y → X) (u : Y → D) (i : ∀ y, A (r y)) (s : ∀ y, S (r y)),
      P u (fun y => e (r y)) → P u (fun y => enc (r y) (i y)) →
      P u (fun y => state (r y) (s y)) →
      P u (fun y => state (r y) (next (r y) (s y) (i y)))) :
    P e (fun x => state x ((l x).foldl (next x) (start x))) := by
  let src (z : Σ x, A x × S x) := D.pair (e z.1) (.pair (enc z.1 z.2.1) (state z.1 z.2.2))
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := init
  obtain ⟨c,hc⟩ := bound
  obtain ⟨f,hf⟩ := body Sigma.fst src (fun z => z.2.1) (fun z => z.2.2)
    (arg src).fst (arg src).snd.fst (arg src).snd.snd
  refine ⟨.fold p q c f, fun x => ?_⟩
  let applyStep (s : D) (i : A x) := D.clip (cap x) (f.eval (.pair (e x) (.pair (enc x i) s)))
  let acc (pre : List (A x)) := pre.foldl (next x) (start x)
  have aux (ys pre : List (A x)) (le : pre ++ ys = l x) :
      ys.foldl applyStep (state x (acc pre)) = state x (ys.foldl (next x) (acc pre)) := by
    induction ys generalizing pre with
    | nil => rfl
    | cons i ys ih =>
      have len : (pre ++ [i]) ++ ys = l x := by simpa using le
      have agree : acc (pre ++ [i]) = next x (acc pre) i := by
        rw [show acc (pre ++ [i]) = _ from List.foldl_append]; rfl
      have he : applyStep (state x (acc pre)) i = state x (acc (pre ++ [i])) := by
        have eq := hf ⟨x,i,acc pre⟩
        simp only [src] at eq
        unfold applyStep
        rw [eq,← agree]
        exact D.clip_eq (limit x _ _ len)
      rw [List.foldl_cons,he,ih _ len,agree,List.foldl_cons]
  simp only [Prog.eval,hp,hq,hc,D.items_list,List.foldl_map]
  exact aux (l x) [] (by simp)

private theorem noHits (s : X → Space) (f : ∀ x, (s x).A → (s x).A)
    (i : ∀ x, (s x).A) (l : ∀ x, List (s x).A)
    (h : P e (fun x => (s x).code)) (hf : P e (fun x => (s x).fn (f x)))
    (hi : P e (fun x => (s x).k (i x))) (hl : P e (fun x => (s x).k.pack (l x))) :
    P e (fun x => truth (¬ Hits (f x) (i x) (l x))) := by
  have t := P.map l (fun x => (s x).k.code)
    (fun x j => truth (Reach (f x) (i x) j)) hl (by
      intro Y r u j hu hj
      exact P.reach (s ∘ r) (fun y => f (r y)) (fun y => i (r y)) j
        (h.pull r hu) (hf.pull r hu) (hi.pull r hu) hj)
  have z := P.map l (fun x => (s x).k.code) (fun _ _ => D.bit false)
    hl (fun _ u _ _ _ => P.const u _)
  refine (t.eq z).cast ?_
  intro x
  apply congrArg D.bit
  apply decide_eq_decide.mpr
  constructor
  · intro eq
    have q := congrArg D.items eq
    simp only [D.items_list,List.map_eq_map_iff] at q
    rintro ⟨j,hj,hj'⟩
    have := q j hj
    simp [truth,hj'] at this
  · intro n
    apply congrArg D.list
    exact List.map_eq_map_iff.mpr fun j hj => by
      have nr : ¬ Reach (f x) (i x) j := fun y => n ⟨j,hj,y⟩
      simp [truth,nr]

private theorem count_le {A : Type} (f : A → A) (l : List A) :
    Completion.cycles f l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih => rw [Completion.cycles,List.length_cons]; split <;> omega

private theorem backwards {A : Type} (l : List A) :
    l.foldl (fun l i => i :: l) [] = l.reverse := by
  suffices ∀ a, l.foldl (fun l i => i :: l) a = l.reverse ++ a by rw [this [],List.append_nil]
  induction l with
  | nil => exact fun _ => rfl
  | cons i l ih => intro a; simp [ih]

theorem cycles (s : X → Space) (f : ∀ x, (s x).A → (s x).A)
    (_inj : ∀ x, Function.Injective (f x)) (h : P e (fun x => (s x).code))
    (hf : P e (fun x => (s x).fn (f x))) :
    P e (fun x => D.num (Completion.cycles (f x) (s x).l.xs)) := by
  let code (x : X) (l : List (s x).A) :=
    D.pair ((s x).k.pack l) (.num (Completion.cycles (f x) l))
  have hl : P e (fun x => D.list ((s x).l.xs.map (s x).k.code)) := h
  have result := P.foldPrefix (fun x => (s x).l.xs.reverse) (fun x => (s x).k.code)
    code (fun _ => []) (fun _ l i => i :: l)
    (hl.reverse.cast (fun x => by rw [List.map_reverse]))
    (P.const e (.pair .nil .nil)) (h.pair hl.length) (by
      intro x pre post he
      have eq : (s x).l.xs = post.reverse ++ pre.reverse := by
        rw [← List.reverse_append,he,List.reverse_reverse]
      rw [backwards]
      have le := D.size_append (post.reverse.map (s x).k.code) (pre.reverse.map (s x).k.code)
      have := count_le (f x) pre.reverse
      simp only [code,D.size,D.num_size,Space.code,Key.pack,eq,List.map_append,List.length_append,
        List.length_map] at *
      have pos : ∀ d : D, 0 < d.size := by intro d; cases d <;> simp [D.size]
      have := pos (D.list (post.reverse.map (s x).k.code))
      omega) (by
      intro Y r u i l hu hi ht
      have hn : P u (fun y => D.num (Completion.cycles (f (r y)) (l y))) := ht.snd
      have hn' := noHits (s ∘ r) (fun y => f (r y)) i l (h.pull r hu)
        (hf.pull r hu) hi ht.fst
      refine (hi.pair ht.fst).pair ((hn'.ite hn.succ hn).cast ?_)
      intro y
      rw [Completion.cycles]
      by_cases hy : Hits (f (r y)) (i y) (l y) <;> simp only [hy,not_true,not_false_eq_true,↓reduceIte])
  exact result.snd.cast (fun x => by
    rw [backwards,List.reverse_reverse]; rfl)

#print axioms cycles
end TreeTime.P
