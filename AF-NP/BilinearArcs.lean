import BilinearBase

/-!
First returns on marked points. Positive lengths and return order
determine the whole permutation up to a unique conjugacy preserving
the markers, provided that every orbit meets the markers.
-/
namespace Bilinear

variable {A B : Type} {f : A → A} {g : B → B} {m : I → A} {m' : I → B}
    {s t : I → I} {d e : Vec}

private theorem reverse_iter (l : Lift.Cover A) (hf : Function.Injective f)
    (n : Nat) (x : A) : ∃ k, iter f k (iter f n x) = x := by
  have forwards : Completion.Reach f x (iter f n x) := by
    induction n with
    | zero => exact .refl
    | succ _ ih => exact ih.step
  have iter_of_reach {u v : A} (h : Completion.Reach f u v) : ∃ k, iter f k u = v := by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | step _ ih =>
      obtain ⟨k, rfl⟩ := ih
      exact ⟨k+1, rfl⟩
  exact iter_of_reach (forwards.symm l.xs l.all hf)

theorem covered_of_hits (l : Lift.Cover A) (hf : Function.Injective f)
    (hits : Hits f m) : Covered f m := by
  intro x
  obtain ⟨n, i, h⟩ := hits x
  obtain ⟨k, hk⟩ := reverse_iter l hf n x
  rw [h] at hk
  exact ⟨i, k, hk⟩

theorem hits_of_covered (l : Lift.Cover A) (hf : Function.Injective f)
    (cov : Covered f m) : Hits f m := by
  intro x
  obtain ⟨i, n, rfl⟩ := cov x
  obtain ⟨k, hk⟩ := reverse_iter l hf n (m i)
  exact ⟨k, i, hk⟩

private theorem cancel_iter (hf : Function.Injective f) (n : Nat) :
    Function.Injective (iter f n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ _ ih => exact fun _ _ h => ih (hf h)

-- If two iterates agree, cancel the shorter prefix to find another visit.
private theorem Arcs.le_of_agree (h : Arcs f m s d) (hf : Function.Injective f)
    {i j : I} {u v : Nat} (short : u < d i + v)
    (eq : iter f u (m i) = iter f v (m j)) : u ≤ v := by
  apply Nat.le_of_not_gt
  intro gt
  have hu : u = u-v+v := by omega
  rw [hu, iter_add] at eq
  exact h.inside i (u-v) (by omega) (by omega) j (cancel_iter hf v eq)

theorem Arcs.distinct (h : Arcs f m s d) (hf : Function.Injective f)
    (hm : Function.Injective m) {i j : I} {u v : Nat} (hu : u < d i) (hv : v < d j)
    (eq : iter f u (m i) = iter f v (m j)) : i = j ∧ u = v := by
  have le := h.le_of_agree hf (by omega) eq
  have ge := h.le_of_agree hf (by omega) eq.symm
  have euv : u = v := by omega
  subst v
  exact ⟨hm (cancel_iter hf u eq), rfl⟩

theorem Arcs.inj (h : Arcs f m s d) (hf : Function.Injective f)
    (hm : Function.Injective m) : Function.Injective s := by
  intro i j eq
  have he := (h.stop i).trans ((congrArg m eq).trans (h.stop j).symm)
  have le := h.le_of_agree hf (Nat.lt_add_of_pos_right (h.pos j)) he
  have ge := h.le_of_agree hf (Nat.lt_add_of_pos_right (h.pos i)) he.symm
  rw [Nat.le_antisymm le ge] at he
  exact hm (cancel_iter hf _ he)

theorem Arcs.unique (h : Arcs f m s d) (hm : Function.Injective m)
    (h' : Arcs f m t e) : s = t ∧ d = e := by
  have len : d = e := by
    funext i
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun lt => h.inside i _ (h'.pos i) lt _ (h'.stop i))
      (Nat.le_of_not_gt fun lt => h'.inside i _ (h.pos i) lt _ (h.stop i))
  subst e
  exact ⟨funext fun i => hm ((h.stop i).symm.trans (h'.stop i)), rfl⟩

private theorem least_visit {P : Nat → Prop} (hp : ∃ n, P n) :
    ∃ n, P n ∧ ∀ j, j < n → ¬P j := by
  obtain ⟨n, hn⟩ := hp
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hj'⟩ := earlier
      exact ih j hj hj'
    · exact ⟨n, hn, fun j hj hj' => earlier ⟨j, hj, hj'⟩⟩

theorem firstArcs (hf : Function.Injective f) (hm : Function.Injective m)
    (hits : Hits f m) : ∃ s d, Arcs f m s d ∧ Function.Injective s := by
  have first (i : I) : ∃ j, ∃ n, 0 < n ∧ iter f n (m i) = m j ∧
      ∀ k, 0 < k → k < n → ∀ u, iter f k (m i) ≠ m u := by
    let P (n : Nat) := 0 < n ∧ ∃ j, iter f n (m i) = m j
    have visit : ∃ n, P n := by
      obtain ⟨k, j, hk⟩ := hits (f (m i))
      exact ⟨1+k, by omega, j, by rw [iter_add]; exact hk⟩
    obtain ⟨n, ⟨hn, j, eq⟩, min⟩ := least_visit visit
    exact ⟨j, n, hn, eq, fun k pos lt u he => min k lt ⟨pos, u, he⟩⟩
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice first
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice hs
  have h : Arcs f m s d :=
    ⟨fun i => (hd i).1, fun i => (hd i).2.1, fun i => (hd i).2.2⟩
  exact ⟨s, d, h, h.inj hf hm⟩

theorem Arcs.locate (h : Arcs f m s d) (cov : Covered f m) (x : A) :
    ∃ i j, j < d i ∧ iter f j (m i) = x := by
  obtain ⟨i, n, rfl⟩ := cov x
  induction n with
  | zero => exact ⟨i, 0, h.pos i, rfl⟩
  | succ _ ih =>
    obtain ⟨k, j, lt, eq⟩ := ih
    rw [iter, ← eq]
    by_cases step : j+1 < d k
    · exact ⟨k, j+1, step, rfl⟩
    · have stop := h.stop k
      rw [show d k = j+1 by omega] at stop
      exact ⟨s k, 0, h.pos _, stop.symm⟩

theorem map_unique (cov : Covered f m) {p q : A → B}
    (he : ∀ i, p (m i) = q (m i)) (hp : ∀ x, p (f x) = g (p x))
    (hq : ∀ x, q (f x) = g (q x)) : p = q := by
  funext x
  obtain ⟨i, n, rfl⟩ := cov x
  induction n with
  | zero => exact he i
  | succ _ ih => rw [iter, hp, hq, ih]

abbrev Sites (d : Vec) := Sigma fun i : I => Fin (d i)

namespace Sites

def mark (hd : ∀ i, 0 < d i) (i : I) : Sites d := ⟨i, ⟨0, hd i⟩⟩

theorem inj (hd : ∀ i, 0 < d i) : Function.Injective (mark hd) :=
  fun _ _ h => congrArg Sigma.fst h

private def block (d : Vec) (i : I) : List (Sites d) :=
  List.ofFn fun j : Fin (d i) => (⟨i, j⟩ : Sites d)

private theorem block_index {i : I} {x : Sites d} (h : x ∈ block d i) : x.fst = i := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
  rfl

def cover (d : Vec) : Lift.Cover (Sites d) where
  xs := (Lift.Cover.fin 8).xs.flatMap (block d)
  nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun i _ => Lift.Cover.ofFn ?_, ?_⟩
    · exact fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    · refine List.Pairwise.imp ?_ (Lift.Cover.fin 8).nodup
      intro i j ne a ha b hb eq
      subst b
      exact ne ((block_index ha).symm.trans (block_index hb))
  all x := List.mem_flatMap.mpr
    ⟨x.fst, (Lift.Cover.fin 8).all _, List.mem_ofFn.mpr ⟨x.snd, rfl⟩⟩

theorem length (d : Vec) : (cover d).xs.length = (List.ofFn d).sum := by
  change ((List.ofFn (id : I → I)).flatMap (block d)).length = _
  rw [List.length_flatMap, List.map_ofFn]
  simp only [Function.comp_def, id_eq, block, List.length_ofFn]

private def step (s : I → I) (hd : ∀ i, 0 < d i) (x : Sites d) : Sites d :=
  if h : x.snd.val + 1 < d x.fst then ⟨x.fst, ⟨x.snd.val+1, h⟩⟩
  else mark hd (s x.fst)

private theorem step_inj (hs : Function.Injective s) (hd : ∀ i, 0 < d i) :
    Function.Injective (step s hd) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ eq
  simp only [step, mark] at eq
  split at eq <;> split at eq
  · have hi : i = j := congrArg Sigma.fst eq
    have hu : u.val + 1 = v.val + 1 := congrArg (fun x : Sites d => x.snd.val) eq
    subst j
    rw [Fin.ext (Nat.succ.inj hu)]
  · have : u.val + 1 = 0 := congrArg (fun x : Sites d => x.snd.val) eq
    omega
  · have : 0 = v.val + 1 := congrArg (fun x : Sites d => x.snd.val) eq
    omega
  · have : i = j := hs (congrArg Sigma.fst eq)
    subst j
    rw [Fin.ext (show u.val = v.val by omega)]

noncomputable def perm (hs : Function.Injective s) (hd : ∀ i, 0 < d i) :
    Lift.Perm (Sites d) :=
  let onto := Completion.onto (cover d).xs (cover d).all (step_inj hs hd)
  ⟨step s hd, fun x => Classical.choose (onto x),
    fun _ => step_inj hs hd (Classical.choose_spec (onto _)), fun _ => Classical.choose_spec (onto _)⟩

theorem walk (hs : Function.Injective s) (hd : ∀ i, 0 < d i) (i : I)
    (j : Nat) (lt : j < d i) :
    iter (perm hs hd).f j (mark hd i) = ⟨i, ⟨j, lt⟩⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iter, ih (by omega)]
    exact dite_eq_left lt

theorem arcs (hs : Function.Injective s) (hd : ∀ i, 0 < d i) :
    Arcs (perm hs hd).f (mark hd) s d where
  pos := hd
  stop i := by
    have pos := hd i
    rw [show d i = d i - 1 + 1 by omega, iter, walk hs hd i _ (by omega)]
    exact dite_eq_right (show ¬d i - 1 + 1 < d i by omega)
  inside i j pos lt u eq := by
    rw [walk hs hd i _ lt] at eq
    exact Nat.ne_of_gt pos (congrArg (fun x : Sites d => x.snd.val) eq)

theorem covered (hs : Function.Injective s) (hd : ∀ i, 0 < d i) :
    Covered (perm hs hd).f (mark hd) :=
  fun x => ⟨x.fst, x.snd.val, walk hs hd x.fst _ x.snd.isLt⟩

end Sites

theorem Arcs.full (h : Arcs f m s d) (cov : Covered f m)
    (hs : Lift.Full s) : Lift.Full f := by
  intro P closed x y px
  have invariant (z : A) (hz : P z) (n : Nat) : P (iter f n z) := by
    induction n with
    | zero => exact hz
    | succ _ ih => exact closed _ ih
  obtain ⟨i, u, lt, rfl⟩ := h.locate cov x
  obtain ⟨j, v, rfl⟩ := cov y
  have prev := invariant _ px (d i - u)
  rw [← iter_add, show u + (d i - u) = d i by omega, h.stop] at prev
  have next (k : I) (hk : P (m k)) : P (m (s k)) :=
    (h.stop k) ▸ invariant _ hk (d k)
  exact invariant _ (hs (P ∘ m) next (s i) j prev) v

theorem Sites.full (hs : Function.Injective s) (hd : ∀ i, 0 < d i) (h : Lift.Full s) :
    Lift.Full (Sites.perm hs hd).f :=
  (Sites.arcs hs hd).full (Sites.covered hs hd) h

/-- Number each point by its last marker and the time since that visit. -/
noncomputable def Arcs.coords (h : Arcs f m s d) (hf : Function.Injective f)
    (hm : Function.Injective m) (cov : Covered f m) : Count.Iso (Sites d) A :=
  Count.Iso.ofBijective (fun z => iter f z.snd.val (m z.fst)) (by
    constructor
    · rintro ⟨i,u⟩ ⟨j,v⟩ he
      obtain ⟨rfl, huv⟩ := h.distinct hf hm u.isLt v.isLt he
      rw [Fin.ext huv]
    · intro x
      obtain ⟨i, j, lt, rfl⟩ := h.locate cov x
      exact ⟨⟨i, ⟨j, lt⟩⟩, rfl⟩)

theorem Arcs.conjugate (h : Arcs f m s d) (h' : Arcs g m' s d)
    (hf : Function.Injective f) (hm : Function.Injective m) (cov : Covered f m)
    (hg : Function.Injective g) (hm' : Function.Injective m') (cov' : Covered g m') :
    ∃ e : Count.Iso A B, (∀ i, e.toFun (m i) = m' i) ∧
      ∀ x, e.toFun (f x) = g (e.toFun x) := by
  let a := h.coords hf hm cov
  let b := h'.coords hg hm' cov'
  let e := a.symm.trans b
  have act (i : I) (j : Nat) (lt : j < d i) :
      e.toFun (iter f j (m i)) = iter g j (m' i) :=
    congrArg b.toFun (a.left ⟨i, ⟨j, lt⟩⟩)
  have he (i : I) : e.toFun (m i) = m' i := act i 0 (h.pos i)
  refine ⟨e, he, ?_⟩
  intro x
  obtain ⟨i, j, lt, rfl⟩ := h.locate cov x
  rw [act i j lt]
  change e.toFun (iter f (j+1) (m i)) = iter g (j+1) (m' i)
  by_cases next : j+1 < d i
  · exact act i (j+1) next
  · rw [show j+1 = d i by omega, h.stop, h'.stop, he]

#print axioms firstArcs
#print axioms Arcs.conjugate
#print axioms Sites.arcs
#print axioms Sites.length
#print axioms Sites.full

end Bilinear
