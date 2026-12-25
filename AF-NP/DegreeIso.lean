import DegreeBase

/-!
Padding a common arrow between singleton parts preserves the partition
solutions. The new sites with copied part numbers need not be singletons.
Their images are forced in reverse order starting at the old endpoint.
-/
namespace Count.Pad
open TreeTime Lift
open scoped Classical

variable (z y : ChartInput) (rev : Bool)

private def extend (f : z.I → z.I) : Domain z y → Domain z y
  | .inl i => .inl (f i)
  | .inr (.inl b) => .inr (.inl (b ^^ odd y))
  | .inr (.inr i) => .inr (.inr i)

private def extended (x : Perm z.I) : Perm (Domain z y) where
  f := extend z y x.f
  g := extend z y x.g
  left := by rintro (i | b | i) <;> simp [extend]
  right := by rintro (i | b | i) <;> simp [extend]

private theorem product (hz : Ready z) (x : Partitions z.H z.J z.parts) :
    ∀ t, PJ z y t =
      extend z y x.val.f (extend z y x.val.f (PH z y (extend z y x.val.f t))) := by
  have hu : x.val.f (u z) = u z := hz.first _ (x.property.1 _)
  have hv : x.val.f (v z) = v z := hz.last _ (x.property.1 _)
  rintro (i | b | i)
  · by_cases h : i = u z
    · subst i
      simp [PJ,PH,route,extend,hu]
    · have ne : x.val.f i ≠ u z := fun e => h (x.val.inj (e.trans hu.symm))
      simp [PJ,PH,route,extend,h,ne,x.property.2 i]
  · cases b <;> cases e : odd y <;> simp [PJ,PH,route,extend,e]
  · simp only [PJ,PH,route,extend]
    split <;> simp [hv]

variable (H J : Perm (Domain z y)) (hh : H.f = PH z y) (hj : J.f = PJ z y)

private def liftPart (hz : Ready z) (hh : H.f = PH z y) (hj : J.f = PJ z y)
    (x : Partitions z.H z.J z.parts) : Partitions H J (parts z y rev) := by
  refine ⟨extended z y x.val,?_,?_⟩
  · rintro (i | b | i) <;> simp [extended,extend,parts,x.property.1]
  · intro t
    rw [hh,hj]
    exact product z y hz x t

private theorem oldSite (hz : Ready z) (hy : Ready y) (x : Partitions H J (parts z y rev))
    (i : z.I) : ∃ j, x.val.f (.inl i) = .inl j ∧ z.parts j = z.parts i := by
  have h := x.property.1 (.inl i)
  generalize x.val.f (.inl i) = t at h ⊢
  rcases t with j | b | j
  · exact ⟨j,rfl,by simpa [parts] using h⟩
  · have := hz.bound i
    cases rev <;> simp [parts] at h <;> omega
  · have := hz.bound i
    have := hy.bound y.l.xs[j.val]
    cases rev <;> simp [parts] at h <;> omega

include hh hj in
private theorem restrictPart (hz : Ready z) (hy : Ready y)
    (x : Partitions H J (parts z y rev)) :
    ∃ p : Partitions z.H z.J z.parts, ∀ i, x.val.f (.inl i) = .inl (p.val.f i) := by
  let old := oldSite z y rev H J hz hy x
  let f (i : z.I) := Classical.choose (old i)
  have act (i : z.I) : x.val.f (.inl i) = .inl (f i) := (Classical.choose_spec (old i)).1
  have same (i : z.I) : z.parts (f i) = z.parts i := (Classical.choose_spec (old i)).2
  have inj : Function.Injective f := by
    intro i j e
    apply Sum.inl.inj (β := Bool ⊕ Fin y.l.xs.length)
    apply x.val.inj
    rw [act,act,e]
  let p := GraphSlots.asPerm f ⟨inj,Completion.onto z.l.xs z.l.all inj⟩
  refine ⟨⟨p,same,?_⟩,act⟩
  have hu : f (u z) = u z := hz.first _ (same _)
  have hv : f (v z) = v z := hz.last _ (same _)
  intro i
  change z.J.f i = f (f (z.H.f (f i)))
  by_cases e : i = u z
  · rw [e,hz.join,hu,show z.H.f (u z) = v z from rfl,hv,hv]
  · have ne : f i ≠ u z := fun h => e (inj (h.trans hu.symm))
    have eq := x.property.2 (.inl i)
    simpa [hh,hj,PJ,PH,route,e,ne,act] using eq

-- A common image fixed by the square forces the corresponding arrow.
private theorem force (x : Partitions H J (parts z y rev)) {t r : Domain z y}
    (same : J.f t = H.f r) (fixed : x.val.f (x.val.f (H.f r)) = H.f r) :
    x.val.f t = r := by
  apply H.inj
  apply x.val.inj
  apply x.val.inj
  rw [← x.property.2,same,fixed]

include hh hj in
private theorem copies (x : Partitions H J (parts z y rev))
    (hv : x.val.f (.inl (v z)) = .inl (v z)) (i : Fin y.l.xs.length) :
    x.val.f (.inr (.inr i)) = .inr (.inr i) := by
  have descend (k : Nat) (j : Fin y.l.xs.length) (le : y.l.xs.length ≤ j.val + k) :
      x.val.f (.inr (.inr j)) = .inr (.inr j) := by
    induction k generalizing j with
    | zero => omega
    | succ k ih =>
      apply force z y rev H J x
      · simp only [hh,hj,PJ,PH,route]
      · rw [congrFun hh (.inr (.inr j))]
        simp only [PH,route]
        split
        · next h =>
          have fixed := ih ⟨j.val+1,h⟩ (by simp only; omega)
          rw [fixed,fixed]
        · rw [hv,hv]
  exact descend y.l.xs.length i (by omega)

include hh hj in
private theorem switches (x : Partitions H J (parts z y rev))
    (hu : x.val.f (.inl (u z)) = .inl (u z))
    (h0 : x.val.f (.inr (.inr ⟨0,y.pos⟩)) = .inr (.inr ⟨0,y.pos⟩)) (b : Bool) :
    x.val.f (.inr (.inl b)) = .inr (.inl (b ^^ odd y)) := by
  let B (t : Bool) : Domain z y := .inr (.inl t)
  have one : x.val.f (B (!odd y)) = B true := by
    apply force z y rev H J x
    · simp [B,hh,hj,PJ,PH,route]
    · rw [congrFun hh (B true)]
      simp [PH,route,B,h0]
  have sq : x.val.f (x.val.f (B false)) = B false := by
    simpa [hh,hj,PJ,PH,route,B,hu] using (x.property.2 (.inl (u z))).symm
  have square : x.val.f (x.val.f (B true)) = B true := by
    cases e : odd y
    · rw [e] at one
      change x.val.f (B true) = B true at one
      rw [one,one]
    · rw [e] at one
      change x.val.f (B false) = B true at one
      rw [one] at sq
      rw [sq,one]
  have zero : x.val.f (B (odd y)) = B false := by
    apply force z y rev H J x
    · simp [B,hh,hj,PJ,PH,route]
    · rw [congrFun hh (B false)]
      exact square
  cases e : odd y <;> rw [e] at one zero <;> cases b <;> first | exact one | exact zero

/-- Every padded solution restricts to a unique old solution. Conversely
the copied sites are fixed and the two switches exchange exactly when the
number of copied sites is odd. -/
noncomputable def padIso (z y : ChartInput) (rev : Bool) (hz : Ready z) (hy : Ready y)
    (H J : Perm (Domain z y)) (hh : H.f = PH z y) (hj : J.f = PJ z y) :
    Count.Iso (Partitions z.H z.J z.parts) (Partitions H J (parts z y rev)) := by
  apply Count.Iso.ofBijective (liftPart z y rev H J hz hh hj)
  constructor
  · intro p q eq
    apply Subtype.ext
    apply Perm.ext
    intro i
    exact Sum.inl.inj (congrArg (fun x => x.val.f (.inl i)) eq)
  · intro x
    obtain ⟨p,act⟩ := restrictPart z y rev H J hh hj hz hy x
    have hu : x.val.f (.inl (u z)) = .inl (u z) := by
      rw [act,hz.first _ (p.property.1 _)]
    have hv : x.val.f (.inl (v z)) = .inl (v z) := by
      rw [act,hz.last _ (p.property.1 _)]
    have fixed := copies z y rev H J hh hj x hv
    refine ⟨p,Subtype.ext (Perm.ext ?_)⟩
    rintro (i | b | i)
    · exact (act i).symm
    · exact (switches z y rev H J hh hj x hu (fixed _) b).symm
    · exact (fixed i).symm

#print axioms padIso
end Count.Pad
