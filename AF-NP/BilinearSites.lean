import BilinearArcs

/-!
Physical placement of the eight markers along a predecessor cycle.
Transfer between return diagrams and permutations on the original labels.
-/
namespace Bilinear

def nextM (i : I) := i + 1

def phys {A : Type} (C T : A → A) (x : A) := T (C (T (T (C x))))

variable {A B : Type} {s : I → I} {d e : Vec}
    {C X T U : Lift.Perm A} {m : I → A} {m' : I → B}

theorem nextM_inj : Function.Injective nextM := by
  intro i j
  exact (by decide : ∀ i j : I, nextM i = nextM j → i = j) i j

theorem nextM_full : Lift.Full nextM := by
  intro P step i j pi
  have cycle : ∀ a b : I, ∃ n : I, iter nextM n.val a = b := by decide
  obtain ⟨k, rfl⟩ := cycle i j
  have all (n : Nat) : P (iter nextM n i) := by
    induction n with
    | zero => exact pi
    | succ _ ih => exact step _ ih
  exact all k.val

theorem target_exists (hm : Function.Injective m) :
    ∃ C : Lift.Perm A, Target C.f m := by
  classical
  let c (x : A) := if h : ∃ i, m i = x then m (mate (Classical.choose h)) else x
  have swap (i : I) : c (m i) = m (mate i) := by
    have ex : ∃ j, m j = m i := ⟨i,rfl⟩
    simp only [c, dite_eq_left ex, hm (Classical.choose_spec ex)]
  have fix (x : A) (hx : ∀ i, x ≠ m i) : c x = x := by
    have no : ¬∃ i, m i = x := fun ⟨i,eq⟩ => hx i eq.symm
    exact dite_eq_right no
  have inv (x : A) : c (c x) = x := by
    by_cases h : ∃ i, x = m i
    · obtain ⟨i, rfl⟩ := h
      rw [swap, swap, mate_mate]
    · have eq := fix x fun i hi => h ⟨i,hi⟩
      rw [eq,eq]
  exact ⟨⟨c,c,inv,inv⟩, hm, swap, fix⟩

private theorem target_map {D : Lift.Perm B} (tar : Target C.f m) (tar' : Target D.f m')
    (p : Count.Iso A B) (pm : ∀ i, p.toFun (m i) = m' i) (x : A) :
    p.toFun (C.f x) = D.f (p.toFun x) := by
  by_cases h : ∃ i, x = m i
  · obtain ⟨i, rfl⟩ := h
    rw [tar.swap, pm, pm, tar'.swap]
  · have hn (i : I) : x ≠ m i := fun hi => h ⟨i, hi⟩
    rw [tar.fix _ hn, tar'.fix _ (fun i hi => hn i (p.inj (hi.trans (pm i).symm)))]

theorem phys_inj (C T : Lift.Perm A) : Function.Injective (phys C.f T.f) :=
  T.inj.comp (C.inj.comp (T.inj.comp (T.inj.comp C.inj)))

private theorem push_arcs {f : A → A} {g : B → B} (p : Count.Iso A B)
    (pm : ∀ i, p.toFun (m i) = m' i) (pf : ∀ x, p.toFun (f x) = g (p.toFun x))
    (h : Arcs f m s d) (cov : Covered f m) : Arcs g m' s d ∧ Covered g m' := by
  have walk (i : I) (j : Nat) : p.toFun (iter f j (m i)) = iter g j (m' i) := by
    induction j with
    | zero => exact pm i
    | succ _ ih => rw [iter, pf, ih, iter]
  refine ⟨⟨h.pos,?_,?_⟩,?_⟩
  · intro i
    rw [← walk, h.stop, pm]
  · intro i j hj ht u eq
    rw [← walk, ← pm u] at eq
    exact h.inside i j hj ht u (p.inj eq)
  · intro y
    obtain ⟨x, rfl⟩ := p.surj y
    obtain ⟨i, j, rfl⟩ := cov x
    exact ⟨i, j, (walk i j).symm⟩

/-- Realize the given gaps in the predecessor convention, with the
first marker at label zero. -/
theorem placement_zero (e : Vec) (hpos : ∀ i, 0 < e i) :
    ∃ (C X : Lift.Perm (Fin (List.ofFn e).sum)) (m : I → Fin (List.ofFn e).sum),
      Target C.f m ∧ X.f = Lift.physical ∧ Arcs X.f m nextM e ∧ Covered X.f m ∧
      (m 0).val = 0 := by
  classical
  rw [← Sites.length e]
  let r := Sites.perm nextM_inj hpos
  let b := (Sites.cover e).number r (Sites.mark hpos 0) (Sites.full _ _ nextM_full)
  let p : Count.Iso (Sites e) (Fin (Sites.cover e).xs.length) :=
    ⟨b.rank, b.point, b.getRank, b.rankGet⟩
  let lab := p.toFun ∘ Sites.mark hpos
  have pm (i : I) : p.toFun (Sites.mark hpos i) = lab i := rfl
  have pf (x : Sites e) : p.toFun (r.f x) = (b.table r).f (p.toFun x) := by
    change b.rank (r.f x) = b.rank (r.f (b.point (b.rank x)))
    rw [b.getRank]
  obtain ⟨c, hc⟩ := target_exists (p.inj.comp (Sites.inj hpos))
  let z : Fin (Sites.cover e).xs.length :=
    ⟨0, List.length_pos_of_mem ((Sites.cover e).all (Sites.mark hpos 0))⟩
  have anchored : lab 0 = z := b.rankGet z
  obtain ⟨ar,cov⟩ := push_arcs p pm pf (Sites.arcs _ _) (Sites.covered _ _)
  exact ⟨c, b.table r, lab, hc, funext b.shift, ar, cov, congrArg Fin.val anchored⟩

theorem placement (e : Vec) (hpos : ∀ i, 0 < e i) :
    ∃ (C X : Lift.Perm (Fin (List.ofFn e).sum)) (m : I → Fin (List.ofFn e).sum),
      Target C.f m ∧ X.f = Lift.physical ∧ Arcs X.f m nextM e ∧ Covered X.f m := by
  obtain ⟨C,X,m,tar,hx,ar,cov,_⟩ := placement_zero e hpos
  exact ⟨C,X,m,tar,hx,ar,cov⟩

private def push_perm (p : Count.Iso B A) (V : Lift.Perm B) : Lift.Perm A where
  f x := p.toFun (V.f (p.invFun x))
  g x := p.toFun (V.g (p.invFun x))
  left x := by rw [p.left, V.left, p.right]
  right x := by rw [p.left, V.right, p.right]

/-- A valid walk on a canonical subdivision yields the required permutation
on the prescribed physical cycle, fixing all marker labels in the transport. -/
theorem realize (tar : Target C.f m) (ar : Arcs X.f m nextM e) (cov : Covered X.f m)
    (hs : Function.Injective s) (hd : ∀ i, 0 < d i)
    (good : ∀ {B : Type} (T' C' : Lift.Perm B) (m' : I → B),
      Target C'.f m' → Arcs T'.f m' s d → Covered T'.f m' →
      Arcs (phys C'.f T'.f) m' nextM e ∧ Covered (phys C'.f T'.f) m') :
    ∃ T : Lift.Perm A, Arcs T.f m s d ∧ Covered T.f m ∧ phys C.f T.f = X.f := by
  let V := Sites.perm hs hd
  let r := Sites.mark hd
  obtain ⟨D, tar'⟩ := target_exists (Sites.inj hd)
  obtain ⟨ar', cov'⟩ := good V D r tar' (Sites.arcs hs hd) (Sites.covered hs hd)
  obtain ⟨p, pm, eq⟩ := ar'.conjugate ar (phys_inj D V) tar'.inj cov' X.inj tar.inj cov
  have pd := target_map tar' tar p pm
  let T := push_perm p V
  have pv (x : Sites d) : p.toFun (V.f x) = T.f (p.toFun x) := by
    change p.toFun (V.f x) = p.toFun (V.f (p.invFun (p.toFun x)))
    rw [p.left]
  obtain ⟨ht, ct⟩ := push_arcs p pm pv (Sites.arcs hs hd) (Sites.covered hs hd)
  refine ⟨T, ht, ct, ?_⟩
  funext y
  obtain ⟨x, rfl⟩ := p.surj y
  rw [← eq x]
  simp only [phys, pv, pd]

theorem uniq (tar : Target C.f m) (cov : Covered X.f m)
    (ht : Arcs T.f m s d) (ct : Covered T.f m) (xt : phys C.f T.f = X.f)
    (hu : Arcs U.f m s d) (cu : Covered U.f m) (xu : phys C.f U.f = X.f) : T = U := by
  obtain ⟨p, pm, pt⟩ := ht.conjugate hu T.inj tar.inj ct U.inj tar.inj cu
  have pc := target_map tar tar p pm
  have px (x : A) : p.toFun (X.f x) = X.f (p.toFun x) := by
    conv => lhs; rw [← xt]
    conv => rhs; rw [← xu]
    simp only [phys, pt, pc]
  have pid : p.toFun = id := map_unique cov pm px (fun _ => rfl)
  exact Lift.Perm.ext (fun x => by simpa only [pid,id_eq] using pt x)

#print axioms placement_zero
#print axioms placement
#print axioms realize
#print axioms uniq

end Bilinear
