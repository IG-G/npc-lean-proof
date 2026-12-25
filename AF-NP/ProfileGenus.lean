import ProfilePhysical

/-! Exactness of the genus convention for every solution. Splitting
one cycle by a transposition changes the cycle count of the product
by one in either direction. This gives both the bound and parity. -/
namespace Count.Profile
namespace Genus
open Completion
variable {A : Type}

private theorem identity (l : Lift.Cover A) : Completion.cycles id l.xs = l.xs.length :=
  count_of_size l id (fun {_ _} h => h) ((size_bits l).congr
    ⟨fun f => ⟨f,fun _ => rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩)

private theorem bound (u : A → A) (xs : List A) : Completion.cycles u xs ≤ xs.length := by
  classical
  induction xs with
  | nil => simp [Completion.cycles]
  | cons i xs ih =>
    rw [Completion.cycles,List.length_cons]
    split <;> omega

/-- Detach u i from its cycle. The same transposition joins the two
pieces when applied a second time. -/
private theorem detach [DecidableEq A] (l : Lift.Cover A) {u : A → A}
    (hu : Bijective u) {i : A} (hi : i ≠ u i) :
    Completion.cycles (u ∘ swap i (u i)) l.xs = Completion.cycles u l.xs + 1 := by
  let w := swap i (u i)
  have hw : Bijective (u ∘ w) := hu.comp (swapBij _ _)
  have no : ¬ Reach (u ∘ w) i (u i) :=
    fun p => splitSwap hi (Reach.step .refl) (p.symm l.xs l.all hw.1)
  have joined : Join (u ∘ w) ((u ∘ w) ∘ w) i (u i) := joinSwap l.xs l.all hw no
  rw [show (u ∘ w) ∘ w = u by funext j; simp [w]] at joined
  exact joined.count l.xs l.all hw hu

/-- The nonnegative even defect of the cycle-count inequality. -/
theorem defect (l : Lift.Cover A) {u v : A → A} (hu : Bijective u)
    (hvu : Bijective (v ∘ u)) :
    ∃ k : Nat, 2*k + Completion.cycles (v ∘ u) l.xs + Completion.cycles u l.xs =
      l.xs.length + Completion.cycles v l.xs := by
  classical
  generalize e : l.xs.length - Completion.cycles u l.xs = d
  induction d using Nat.strongRecOn generalizing u with
  | ind d ih =>
    by_cases zero : u = id
    · subst u
      refine ⟨0,?_⟩
      rw [identity,Function.comp_id]
      omega
    obtain ⟨i,hi⟩ : ∃ i, i ≠ u i := Classical.byContradiction fun no =>
      zero (funext fun i => Eq.symm (Classical.byContradiction fun h => no ⟨i,h⟩))
    let w := swap i (u i)
    have plus : Completion.cycles (u ∘ w) l.xs = Completion.cycles u l.xs + 1 := detach l hu hi
    have le := bound (u ∘ w) l.xs
    have lt : l.xs.length - Completion.cycles (u ∘ w) l.xs < d := by omega
    have hw : Bijective w := swapBij _ _
    obtain ⟨k,hk⟩ := ih _ lt (hu.comp hw) (hvu.comp hw) rfl
    change 2*k + Completion.cycles ((v ∘ u) ∘ swap i (u i)) l.xs +
      Completion.cycles (u ∘ w) l.xs = _ at hk
    rcases swapDelta l.xs l.all hvu hi with h | h
    · exact ⟨k,by omega⟩
    · exact ⟨k+1,by omega⟩

variable {n : Nat}

private theorem descend {i j : Nat} (hi : i < n) (le : j ≤ i) :
    Reach Lift.physical (⟨i,hi⟩ : Fin n) ⟨j,by omega⟩ := by
  induction le with
  | refl => exact .refl
  | @step i _ ih =>
    have step : Reach Lift.physical (⟨i+1,hi⟩ : Fin n) ⟨i,by omega⟩ := .step .refl
    exact step.trans (ih (by omega))

theorem physical_full : Full (Lift.physical (n := n)) := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  have zero := descend hi (Nat.zero_le i)
  have last : Reach Lift.physical (⟨i,hi⟩ : Fin n) ⟨n-1,by omega⟩ := zero.step
  exact last.trans (descend (by omega) (by omega))

private theorem conjugate (q : Lift.Perm (Fin n)) :
    Full (q.f ∘ Lift.physical ∘ q.g) := by
  have transport (a b : Fin n) (h : Reach Lift.physical a b) :
      Reach (q.f ∘ Lift.physical ∘ q.g) (q.f a) (q.f b) := by
    induction h with
    | refl => exact .refl
    | step _ ih => simpa only [Function.comp_apply,q.left] using ih.step
  intro i j
  simpa only [q.right] using transport (q.g i) (q.g j) (physical_full _ _)

private theorem bijective (q : Lift.Perm A) : Bijective q.f :=
  ⟨q.inj,fun i => ⟨q.g i,q.right i⟩⟩

theorem balance (hn : 0 < n) (C : Lift.Perm (Fin n))
    (x : Lift.Solutions C.f Lift.physical) :
    ∃ k : Nat, 2*k + Completion.cycles C.f (Lift.Cover.fin n).xs +
      Completion.cycles (cube x.val.f) (Lift.Cover.fin n).xs = n+1 := by
  let l := Lift.Cover.fin n
  let q := x.val.comp x.val
  let v := q.f ∘ Lift.physical ∘ q.g
  have form : v ∘ cube x.val.f = C.f := by
    funext i
    simp only [v,q,Lift.Perm.comp,Function.comp_apply,cube,x.val.left,x.property]
  have len : l.xs.length = n := List.length_ofFn
  have nonempty : l.xs ≠ [] := fun h => by simp [h] at len; omega
  have three : Bijective (cube x.val.f) :=
    (bijective x.val).comp ((bijective x.val).comp (bijective x.val))
  have whole : Bijective (v ∘ cube x.val.f) := form.symm ▸ bijective C
  have h := defect l three whole
  rw [form,len,cycles_full (conjugate q) l.xs nonempty] at h
  exact h

end Genus

/-- For every solution at positive degree the genus convention involves
an exact subtraction and an exact division by two. -/
theorem genus_exact {n : Nat} (hn : 0 < n) (C : Lift.Perm (Fin n))
    (x : Lift.Solutions C.f Lift.physical) :
    2*genus C x.val + Completion.cycles C.f (Lift.Cover.fin n).xs +
      Completion.cycles (cube x.val.f) (Lift.Cover.fin n).xs = n+1 := by
  obtain ⟨k,h⟩ := Genus.balance hn C x
  unfold genus
  omega

#print axioms Genus.defect
#print axioms Genus.physical_full
#print axioms genus_exact
end Count.Profile
