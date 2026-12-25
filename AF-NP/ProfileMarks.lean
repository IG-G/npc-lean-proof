import ProfileCorePaths

/-! Marked occurrences for the comparison words. Append two edge entries
per list position to the exhaustive edge enumeration. This also handles
repeated wires and leaves the original edges available. -/
namespace Count.Profile
open GraphSAT TreeTime
open GraphSlots (Occ vertex cross occCover cross_length)

structure Marks (a : Net) (L : List a.V) where
  T : Nat
  pos : 0 < T
  r : Fin T → Edge (formula a).V (formula a).Q
  onto : Function.Surjective r
  u : Nat
  e : Iso (Fin u ⊕ Fin L.length × Bool × Bool) (Occ (Fin T × Pos))
  count : u + 4 * L.length = 12 * T
  spec : ∀ (i : Fin L.length) (b c : Bool),
    vertex (triangles (graph (formula a).f) r) (e.toFun (.inr (i,b,c))) =
      Sum.inl (if b then palette .mid else lit (.inl (L.get i)) false)

private theorem complement {A B : Type} (a : Lift.Cover A) (b : Lift.Cover B)
    (f : A → B) (hf : Function.Injective f) :
    ∃ (u : Nat) (e : Iso (Fin u ⊕ A) B),
      u + a.xs.length = b.xs.length ∧ ∀ x, e.toFun (.inr x) = f x := by
  let outside (y : B) := ¬ ∃ x, f x = y
  obtain ⟨l,_⟩ := Size.part (A := B) (n := b.xs.length) ⟨b,rfl⟩ outside
  let k := numbering l
  let g := Sum.elim (Subtype.val ∘ k.toFun) f
  have inj : Function.Injective g := by
    rintro (i | i) (j | j) eq
    · exact congrArg Sum.inl (k.inj (Subtype.ext eq))
    · exact False.elim ((k.toFun i).property ⟨j,eq.symm⟩)
    · exact False.elim ((k.toFun j).property ⟨i,eq⟩)
    · exact congrArg Sum.inr (hf eq)
  have onto : Function.Surjective g := by
    intro y
    by_cases h : ∃ x, f x = y
    · obtain ⟨x,rfl⟩ := h
      exact ⟨.inr x,rfl⟩
    · obtain ⟨i,hi⟩ := k.surj ⟨y,h⟩
      exact ⟨.inl i,congrArg Subtype.val hi⟩
  let e := Iso.ofBijective g ⟨inj,onto⟩
  refine ⟨_,e,?_,fun _ => rfl⟩
  let c := combine (Lift.Cover.fin l.xs.length) a
  have size : Size (Fin l.xs.length ⊕ A) (l.xs.length + a.xs.length) :=
    ⟨c, by simp [c,combine_length,Lift.Cover.fin]⟩
  exact (size.congr e).eq.symm.trans (Size.eq ⟨b,rfl⟩)

def markCount (a : Net) (L : List a.V) : Nat :=
  (edges (formula a).vars (formula a).clauses).xs.length + 2 * L.length

theorem markCount_eq (a : Net) (L : List a.V) :
    markCount a L = 3 + 3 * (formula a).vars.xs.length +
      15 * (formula a).clauses.xs.length + 2 * L.length := by
  rw [markCount, edge_count]

private def markEdge (a : Net) (L : List a.V) (x : Fin L.length × Bool) :
    Edge (formula a).V (formula a).Q :=
  if x.2 then .inl .mid else .inr (.inl (.inl (L.get x.1),.left))

private theorem markEdge_spec (a : Net) (L : List a.V)
    (i : Fin L.length) (b : Bool) :
    graph (formula a).f (markEdge a L (i,b)) false =
      (if b then palette .mid else lit (.inl (L.get i)) false) := by
  cases b <;> rfl

theorem marks_exists (a : Net) (L : List a.V) :
    ∃ m : Marks a L, m.T = markCount a L := by
  let base := edges (formula a).vars (formula a).clauses
  let idx := Lift.Cover.fin L.length
  let entries := combine base (cross idx GraphSlots.bits)
  let T := entries.xs.length
  have count : T = markCount a L := by
    simp [T,entries,combine_length,cross_length,idx,Lift.Cover.fin,GraphSlots.bits,base,markCount,
      Nat.mul_comm]
  have pos : 0 < T := by rw [count,markCount_eq]; omega
  let k := numbering entries
  let r : Fin T → Edge (formula a).V (formula a).Q :=
    Sum.elim id (markEdge a L) ∘ k.toFun
  have onto : Function.Surjective r := by
    intro x
    exact ⟨k.invFun (.inl x),by simp [r,k.right]⟩
  let select (x : Fin L.length × Bool × Bool) : Occ (Fin T × Pos) :=
    (((k.invFun (.inr (x.1,x.2.1)),.left), x.2.2),x.2.2)
  have inj : Function.Injective select := by
    rintro ⟨i,b,c⟩ ⟨j,d,e⟩ h
    obtain ⟨t,rfl⟩ := Prod.mk.inj h
    have q := congrArg k.toFun (Prod.mk.inj (Prod.mk.inj t).1).1
    change k.toFun (k.invFun (.inr (i,b))) = k.toFun (k.invFun (.inr (j,d))) at q
    rw [k.right,k.right] at q
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj q)
    rfl
  let marked := cross idx (cross GraphSlots.bits GraphSlots.bits)
  let all := occCover (cross (Lift.Cover.fin T) positions)
  obtain ⟨u,e,n,spec⟩ := complement marked all select inj
  refine ⟨⟨T,pos,r,onto,u,e,?_,?_⟩,count⟩
  · simp only [marked,idx,all,occCover,cross_length,GraphSlots.bits,positions,
      Lift.Cover.fin,List.length_ofFn,List.length_cons,List.length_nil] at n
    omega
  · intro i b c
    rw [spec]
    change triangles (graph (formula a).f) r (k.invFun (.inr (i,b)),.left) (c ^^ c) = _
    rw [Bool.xor_self]
    change Sum.inl (graph (formula a).f (r (k.invFun (.inr (i,b)))) false) = _
    have h : r (k.invFun (.inr (i,b))) = markEdge a L (i,b) := by
      simp [r,k.right]
    rw [h,markEdge_spec]
    rfl

noncomputable def marks (a : Net) (L : List a.V) : Marks a L :=
  Classical.choose (marks_exists a L)

theorem marks_count (a : Net) (L : List a.V) :
    (marks a L).T = markCount a L :=
  Classical.choose_spec (marks_exists a L)

#print axioms marks_exists
#print axioms marks_count
end Count.Profile
