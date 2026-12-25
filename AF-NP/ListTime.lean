import Uniform
namespace TreeTime
variable {X : Type}
namespace D
theorem size_append (a b : List D) :
    (list (a ++ b)).size + 1 = (list a).size + (list b).size := by
  induction a <;> simp_all <;> omega

theorem mem_size {a : D} {l : List D} (h : a ∈ l) : a.size ≤ (list l).size := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    simp only [list,size]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem prepend (cap : D) (xs ys : List D)
    (le : (list xs).size + (list ys).size ≤ cap.size + 1) :
    xs.foldl (fun s i => clip cap (pair i s)) (list ys) = list (xs.reverse ++ ys) := by
  induction xs generalizing ys with
  | nil => simp
  | cons i xs ih =>
    simp only [list, size] at le
    have := show 0 < (list xs).size by cases list xs <;> simp
    rw [List.foldl_cons,clip_eq (by simp; omega),List.reverse_cons,List.append_assoc]
    exact ih (i :: ys) (by simp; omega)

def cat (a b : Prog) : Prog :=
  let step := Prog.pair (.fst (.snd .arg)) (.snd (.snd .arg))
  .fold (.fold a .nil a step) b (.pair a b) step

theorem cat_eval (a b : Prog) (d : D) :
    (cat a b).eval d = list ((a.eval d).items ++ (b.eval d).items) := by
  have r := prepend (a.eval d) (a.eval d).items [] (by simp)
  have size_rev (l : List D) : (list l.reverse).size = (list l).size := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.reverse_cons]
      have h := size_append l.reverse [i]
      simp only [list,size] at h ⊢
      omega
  have s := prepend (.pair (a.eval d) (b.eval d)) (a.eval d).items.reverse
    (b.eval d).items (by rw [size_rev]; simp; omega)
  simp only [list, List.append_nil] at r
  simp only [cat,Prog.eval,snd,fst,r,items_list]
  simpa only [list_items,List.reverse_reverse] using s

theorem flatten_bound (l : List (List D)) :
    (list l.flatten).size ≤ (list (l.map list)).size := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have := size_append x l.flatten
    simp only [List.flatten_cons,List.map_cons,list,size]
    omega

private theorem joinLists (cap : D) (l : List (List D)) (ys : List D)
    (le : (list (ys ++ l.flatten)).size ≤ cap.size) :
    (l.map list).foldl (fun s i => clip cap (list (s.items ++ i.items))) (list ys) =
      list (ys ++ l.flatten) := by
  induction l generalizing ys with
  | nil => simp
  | cons x l ih =>
    rw [List.flatten_cons,← List.append_assoc] at le ⊢
    have h := size_append (ys ++ x) l.flatten
    have := show 0 < (list l.flatten).size by cases list l.flatten <;> simp
    rw [List.map_cons,List.foldl_cons,items_list,items_list,clip_eq (by omega)]
    exact ih _ le

end D
namespace P
variable {e : X → D} {a b : X → List D}
theorem append (h : P e (fun x => D.list (a x))) (k : P e (fun x => D.list (b x))) :
    P e (fun x => D.list (a x ++ b x)) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨D.cat p q,fun x => by rw [D.cat_eval,hp,hq,D.items_list,D.items_list]⟩

theorem flatten {l : X → List (List D)}
    (h : P e (fun x => D.list ((l x).map D.list))) : P e (fun x => D.list (l x).flatten) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.fold p .nil p (D.cat (.snd (.snd .arg)) (.fst (.snd .arg))), fun x => ?_⟩
  simp only [Prog.eval,hp,D.items_list,D.cat_eval,D.fst,D.snd]
  simpa only [D.list,List.nil_append] using
    D.joinLists (D.list ((l x).map D.list)) (l x) [] (by simpa using D.flatten_bound (l x))

theorem flatMap {A : X → Type} (l : ∀ x, List (A x)) (enc : ∀ x, A x → D)
    (out : ∀ x, A x → List D) (h : P e (fun x => D.list ((l x).map (enc x))))
    (body : ∀ {Y : Type} (r : Y → X) (u : Y → D) (i : ∀ y, A (r y)),
      P u (fun y => e (r y)) → P u (fun y => enc (r y) (i y)) →
      P u (fun y => D.list (out (r y) (i y)))) :
    P e (fun x => D.list ((l x).flatMap (out x))) := by
  refine (P.flatten (l := fun x => (l x).map (out x)) (e := e) ?_).cast ?_
  · simp only [List.map_map]; exact P.map l enc (fun x i => .list (out x i)) h body
  · intro x; rw [List.flatMap_def]

theorem fold {A S : X → Type} (l : ∀ x, List (A x)) (enc : ∀ x, A x → D)
    (state : ∀ x, S x → D) (start : ∀ x, S x) (next : ∀ x, S x → A x → S x)
    {cap : X → D} (h : P e (fun x => D.list ((l x).map (enc x))))
    (init : P e (fun x => state x (start x))) (bound : P e cap)
    (limit : ∀ x s, (state x s).size ≤ (cap x).size)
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
  simp only [Prog.eval,hp,hq,hc,D.items_list,List.foldl_map]
  generalize start x = s
  induction l x generalizing s with
  | nil => rfl
  | cons i l ih =>
    have eq := hf ⟨x,i,s⟩
    simp only [src] at eq
    rw [List.foldl_cons,List.foldl_cons,eq,D.clip_eq (limit _ _)]
    exact ih _
end P
end TreeTime
