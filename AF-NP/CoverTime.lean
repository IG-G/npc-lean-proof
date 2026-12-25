import ListTime
import NatTime
import CNFTime

namespace TreeTime
open Lift
variable {X : Type} {e : X → D} {A B : X → Type}
namespace P
theorem cross (k : ∀ x, Key (A x)) (j : ∀ x, Key (B x))
    (l : ∀ x, Cover (A x)) (m : ∀ x, Cover (B x))
    (h : P e (fun x => (k x).pack (l x).xs))
    (g : P e (fun x => (j x).pack (m x).xs)) :
    P e (fun x => ((k x).prod (j x)).pack (GraphSlots.cross (l x) (m x)).xs) := by
  refine (P.flatMap (fun x => (l x).xs) (fun x => (k x).code)
    (fun x i => (m x).xs.map (fun b => .pair (k x i) (j x b))) h ?_).cast ?_
  · intro Y r u i _h hi
    refine P.map (fun y => (m (r y)).xs) (fun y => (j (r y)).code)
      (fun y b => .pair (k (r y) (i y)) (j (r y) b)) (g.pull r _h) ?_
    intro Z s v b hv hb
    exact (hi.pull s hv).pair hb
  · intro x
    simp [Key.pack,GraphSlots.cross,List.map_flatMap,List.map_map,Function.comp_def,Key.prod]

theorem combine (k : ∀ x, Key (A x)) (j : ∀ x, Key (B x))
    (l : ∀ x, Cover (A x)) (m : ∀ x, Cover (B x))
    (h : P e (fun x => (k x).pack (l x).xs))
    (g : P e (fun x => (j x).pack (m x).xs)) :
    P e (fun x => ((k x).sum (j x)).pack (GraphSAT.combine (l x) (m x)).xs) := by
  have v := P.map (fun x => (l x).xs) (fun x => (k x).code)
    (fun x i => D.pair (.bit false) (k x i)) h
    (fun _ u _ _ hi => (P.const u _).pair hi)
  have w := P.map (fun x => (m x).xs) (fun x => (j x).code)
    (fun x i => D.pair (.bit true) (j x i)) g
    (fun _ u _ _ hi => (P.const u _).pair hi)
  refine (v.append w).cast ?_
  intro x
  simp [Key.pack,GraphSAT.combine,List.map_map,Function.comp_def,Key.sum]

theorem keys (k : ∀ x, Key (A x)) (l : ∀ x, Cover (A x)) (f : ∀ x, A x → D)
    (h : P e (fun x => (k x).tab (l x).xs (f x))) :
    P e (fun x => (k x).pack (l x).xs) :=
  P.map (fun x => (l x).xs) (fun x i => .pair (k x i) (f x i))
    (fun x => (k x).code) h (fun _ _ _ _ hi => hi.fst)

theorem tab (k : ∀ x, Key (A x)) (l : ∀ x, Cover (A x)) (f : ∀ x, A x → D)
    (h : P e (fun x => (k x).pack (l x).xs))
    (body : ∀ {Y : Type} (r : Y → X) (u : Y → D) (i : ∀ y, A (r y)),
      P u (fun y => e (r y)) → P u (fun y => k (r y) (i y)) →
      P u (fun y => f (r y) (i y))) :
    P e (fun x => (k x).tab (l x).xs (f x)) :=
  P.map (fun x => (l x).xs) (fun x => (k x).code)
    (fun x i => .pair (k x i) (f x i)) h
    (fun r u i hr hi => hi.pair (body r u i hr hi))

private theorem lookup_some {α : Type} (k : Key α) (i : α) (xs : List α)
    (s : Option α) (found : i ∈ xs ∨ s = some i) :
    xs.foldl (fun old a => if k i = k a then some a else old) s = some i := by
  induction xs generalizing s with
  | nil => exact found.resolve_left (by simp)
  | cons a xs ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · rename_i h; exact .inr (congrArg some (k.inj h).symm)
    · rename_i ne; simpa [show i ≠ a from fun h => ne (congrArg k.code h)] using found

theorem lookup (k : ∀ x, Key (A x)) (l : ∀ x, Cover (A x)) (f : ∀ x, A x → D)
    (i : ∀ x, A x) (h : P e (fun x => (k x).tab (l x).xs (f x)))
    (a : P e (fun x => k x (i x))) : P e (fun x => f x (i x)) := by
  let st (x : X) (s : Option (A x)) := s.elim D.nil (f x)
  let step (x : X) (s : Option (A x)) (j : A x) :=
    if k x (i x) = k x j then some j else s
  refine (P.fold (fun x => (l x).xs) (fun x j => .pair (k x j) (f x j))
    st (fun _ => none) step h (P.const e .nil) h ?_ ?_).cast ?_
  · intro x s
    cases s with
    | none =>
      change 1 ≤ _
      unfold Key.tab; cases D.list _ <;> simp
    | some j =>
      have le := D.mem_size (a := D.pair (k x j) (f x j))
        (l := (l x).xs.map (fun t => D.pair (k x t) (f x t)))
        (List.mem_map.mpr ⟨j,(l x).all j,rfl⟩)
      change (f x j).size ≤ _
      unfold Key.tab
      simp only [D.size] at le; omega
  · intro Y r u j s hu hj hs
    refine (((a.pull r hu).eq hj.fst).cond hj.snd hs).cast ?_
    intro y
    by_cases v : k (r y) (i (r y)) = k (r y) (j y) <;> simp [v,step,st]
  · intro x
    unfold step
    rw [lookup_some (k x) (i x) _ none (.inl ((l x).all _))]
    rfl
theorem reverse {xs : X → List D} (h : P e (fun x => D.list (xs x))) :
    P e (fun x => D.list (xs x).reverse) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.fold p .nil p (.pair (.fst (.snd .arg)) (.snd (.snd .arg))),fun x => ?_⟩
  simp only [Prog.eval,hp,D.items_list,D.fst,D.snd]
  simpa only [D.list,List.append_nil] using D.prepend (D.list (xs x)) (xs x) [] (by simp)

private theorem indexAux (l : List D) (a cap : D) (le : (D.num l.length).size ≤ cap.size) :
    l.reverse.foldl (fun s i => D.clip cap (if a = i then .nil else .pair .nil s)) D.nil =
      D.num (l.idxOf a) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,List.foldl_append,ih (by simp at le ⊢; omega),List.foldl_cons,
      List.foldl_nil,List.idxOf_cons]
    have := List.idxOf_le_length (a := a) (l := l)
    simp only [List.length_cons,D.num_size] at le
    by_cases h : a = i
    · subst i; simp [D.clip,show 1 ≤ cap.size by omega]
    · simp [h, Ne.symm h,D.clip]; omega

theorem idxOf {xs : X → List D} {a : X → D} (h : P e (fun x => D.list (xs x))) (k : P e a) :
    P e (fun x => D.num ((xs x).idxOf (a x))) := by
  obtain ⟨p,hp⟩ := h.reverse
  obtain ⟨q,hq⟩ := k
  obtain ⟨c,hc⟩ := h.length
  refine ⟨.fold p .nil c (.branch (.eq (.comp q (.fst .arg)) (.fst (.snd .arg)))
    .nil (.pair .nil (.snd (.snd .arg)))), fun x => ?_⟩
  have law (i j : D) : D.bit (decide (i = j)) = D.bit true ↔ i = j := by
    by_cases eq : i = j <;> simp [eq]
  simp only [Prog.eval,hp,hq,hc,D.items_list,D.fst,D.snd,law]
  exact indexAux _ _ _ (Nat.le_refl _)
end P

theorem Key.idxOf_map {α : Type} [BEq α] [LawfulBEq α] (k : Key α) (l : List α) (a : α) :
    (l.map k.code).idxOf (k a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons,ih]
    by_cases h : b = a
    · simp [h]
    · have ne : k b ≠ k a := fun e => h (k.inj e)
      simp [ne,h]

end TreeTime
