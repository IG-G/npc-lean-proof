import ProfileRoutingRelay

/-! Simultaneous phase choices. At each string, exchange the two outgoing
tracks if they still lie in different cycles. Earlier joins survive.
The first relay connects banks one and two, and the second attaches every
vertex of bank three. This works for every second permutation. -/
namespace Count.Profile.Routing
open Completion

variable {C P L : Type}

private theorem joinPhases {A : Type} (l : Lift.Cover A)
    {path : A × Bool → A × Bool} (bij : Bijective path) (ys : List A) :
    ∃ choice, ∀ i ∈ ys, Reach (run path id choice) (i,false) (i,true) := by
  classical
  induction ys with
  | nil => exact ⟨fun _ => false,by simp⟩
  | cons i ys ih =>
    obtain ⟨old,done⟩ := ih
    by_cases h : Reach (run path id old) (i,false) (i,true)
    · refine ⟨old,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h
      · exact done j hj
    have link := joinSwap _ (twoCover l.xs l.all) (runBij bij Bijective.id old) h
    refine ⟨fun j => if j = i then !old i else old j, ?_⟩
    rw [flipString]
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact link.link
    · exact link.keep (done j hj)

theorem fullBanksOfJoined (l : Lift.Cover P) (a : Plan P) (full : Full a.σ.f)
    {path : Bank P × Bool → Bank P × Bool}
    (bij : Bijective path)
    (first : ∀ i, path (one i,false) = (two (a.σ.f i),true))
    (other : ∀ i, path (one i,true) = (two (a.σ.f (a.σ.f i)),false))
    (last : ∀ i, path (two i,false) = (three (a.τ.f i),true))
    (short : Bank P → Bool)
    (joins : ∀ i, Reach (run path id short) (i,false) (i,true)) :
    Full (run path id short) := by
  let m := bankCover l
  let f := run path id short
  have rev {i j} (r : Reach f i j) := r.symm _ (twoCover m.xs m.all)
    (runBij bij Bijective.id short).1
  have same (i : Bank P) (b c : Bool) : Reach f (i,b) (i,c) := by
    cases b <;> cases c
    · exact .refl
    · exact joins i
    · exact rev (joins i)
    · exact .refl
  have arc {i j b c} (eq : path (i,b) = (j,c)) : Reach f (i,false) (j,false) := by
    have e : f (i,short i ^^ b) = (j,c) := by simpa [f,run] using eq
    exact (same i false (short i ^^ b)).step.trans (e.symm ▸ same j c false)
  have cycle (i : P) : Reach f (two i,false) (two (a.σ.f i),false) := by
    have u := arc (first (a.σ.g i))
    have v := arc (other (a.σ.g i))
    rw [a.σ.right] at u v
    exact (rev u).trans v
  have middle (i j : P) : Reach f (two i,false) (two j,false) := by
    induction full i j with
    | refl => exact .refl
    | step _ ih => exact ih.trans (cycle _)
  have near (p : Bank P) : ∃ i, Reach f (p,false) (two i,false) := by
    rcases p with i | i | i
    · exact ⟨_,arc (first i)⟩
    · exact ⟨_,.refl⟩
    · have h := arc (last (a.τ.g i))
      rw [a.τ.right] at h
      exact ⟨_,rev h⟩
  rintro ⟨i,b⟩ ⟨j,c⟩
  obtain ⟨p,hp⟩ := near i
  obtain ⟨q,hq⟩ := near j
  exact ((same i b false).trans hp).trans
    ((middle p q).trans ((rev hq).trans (same j false c)))

theorem Walk.stop_eq {f : C → C ⊕ P} {i p q}
    (w : Walk f i q) (e : f i = .inr p) : q = p := by
  cases w with
  | stop t => exact Sum.inr.inj (t.symm.trans e)
  | step t _ => rw [e] at t; contradiction

theorem euler {c : Core C P L} (ok : Good c) (l : Lift.Cover P)
    (a : Plan P) (full : Full a.σ.f) :
    ∃ (path : Lift.Perm (Bank P × Bool)) (short : Bank P → Bool),
      (∀ p, Walk (relay c a).alt ((relay c a).headAlt p) (path.f p)) ∧
      Full (run path.f id short) := by
  have good := ok.relay_good a
  obtain ⟨path,walk⟩ := path_exists (GraphSlots.cross (bankCover l) GraphSlots.bits)
    good.alt_inj good.alt
  have bij : Bijective path.f := ⟨path.inj,fun i => ⟨_,path.right i⟩⟩
  obtain ⟨short,joins⟩ := joinPhases (bankCover l) bij (bankCover l).xs
  refine ⟨path,short,walk,fullBanksOfJoined l a full bij ?_ ?_ ?_ short
    (fun i => joins i ((bankCover l).all i))⟩
  · intro i
    apply (walk (one i,false)).stop_eq
    simp [Core.headAlt,Core.alt,relay,one,entry,enlarge]
  · intro i
    exact (walk (one i,true)).stop_eq rfl
  · intro i
    apply (walk (two i,false)).stop_eq
    simp [Core.headAlt,Core.alt,relay,two,entry,enlarge]

#print axioms euler
end Count.Profile.Routing
