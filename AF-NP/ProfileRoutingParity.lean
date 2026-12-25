import ProfileRouting

/-! Extend one public string by six sites. The same relays and the same
residues realize the same returns. The new partition has six more sites,
with exactly six more cube cycles in the public overhead and the same
number of cycles of J. -/
namespace Count.Profile.Routing
open Completion
open scoped Classical

variable {C P L A B : Type}

private theorem full_injective {f : A → A} (h : Full f) : Function.Injective f := by
  intro i j e
  have path {x} (r : Reach f i x) : ∃ g : A → A, g i = x ∧ ∀ z, g (f z) = f (g z) := by
    induction r with
    | refl => exact ⟨id,rfl,fun _ => rfl⟩
    | step _ ih =>
      obtain ⟨g,hi,comm⟩ := ih
      exact ⟨f ∘ g,congrArg f hi,fun z => congrArg f (comm z)⟩
  obtain ⟨g,hi,comm⟩ := path (h i j)
  have fixed (z) : g z = z := by
    induction h (f i) z with
    | refl => rw [comm,hi,e]
    | step _ ih => rw [comm,ih]
  exact (fixed i).symm.trans hi

private theorem full_surjective {f : A → A} (h : Full f) : Function.Surjective f := by
  intro i
  have hit {j} (r : Reach f (f i) j) : ∃ k, f k = j := by
    cases r with
    | refl => exact ⟨i,rfl⟩
    | step => exact ⟨_,rfl⟩
  exact hit (h _ _)

section Stretch
variable (f : B → C → C ⊕ P) (head : B → P → C) (next : B → B)
  (turn : ∀ b, next (next b) = b)

private def move (len : P → Nat) (x : Domain C len × B) : Domain C len × B :=
  (thread len (f x.2) (head x.2) x.1,next x.2)

private theorem next_site {len : P → Nat} (p : P) (k : Nat) (b : B) (lt : k < len p) :
    move f head next len (.inr ⟨p,⟨k,by omega⟩⟩,b) =
      (.inr ⟨p,⟨k+1,by omega⟩⟩,next b) := by
  simp [move,thread,lt]

include turn in
private theorem pairs {len : P → Nat} (p : P) (b : B) (j n : Nat)
    (lt : j + 2*n ≤ len p) :
    Reach (move f head next len) (.inr ⟨p,⟨j,by omega⟩⟩,b)
      (.inr ⟨p,⟨j+2*n,by omega⟩⟩,b) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have h := (ih (by omega)).step.step
    rw [next_site _ _ _ p (j+2*n) _ (by omega),
        next_site _ _ _ p (j+2*n+1) _ (by omega),turn] at h
    exact h

private theorem to_core {len : P → Nat} (p : P) (i : Fin (len p+1)) (b : B) :
    ∃ j d, Reach (move f head next len) (.inr ⟨p,i⟩,b) (.inl j,d) := by
  by_cases lt : i.val < len p
  · obtain ⟨j,d,h⟩ := to_core (len := len) p ⟨i.val+1,by omega⟩ (next b)
    have r := Reach.step (f := move f head next len) (x := (.inr ⟨p,i⟩,b)) .refl
    rw [next_site f head next p i.val b lt] at r
    exact ⟨j,d,r.trans h⟩
  · have r := Reach.step (f := move f head next len) (x := (.inr ⟨p,i⟩,b)) .refl
    simp only [move,thread,lt,↓reduceDIte] at r
    exact ⟨_,_,r⟩
termination_by len p - i.val
decreasing_by omega

include turn in
private theorem from_start {len : P → Nat} (p : P) (i : Fin (len p+1)) (b : B) :
    ∃ d, Reach (move f head next len) (start len p,d) (.inr ⟨p,i⟩,b) := by
  obtain ⟨k,lt⟩ := i
  induction k generalizing b with
  | zero => exact ⟨b,.refl⟩
  | succ k ih =>
    obtain ⟨d,r⟩ := ih (next b) (by omega)
    have h := r.step
    rw [next_site f head next p k _ (by omega),turn] at h
    exact ⟨d,h⟩

private def inclusion {u v : P → Nat} (h : ∀ p, u p ≤ v p) :
    Domain C u × B → Domain C v × B
  | (.inl i,b) => (.inl i,b)
  | (.inr ⟨p,j⟩,b) => (.inr ⟨p,⟨j.val,by have := h p; omega⟩⟩,b)


include turn in
private theorem preserve {u v : P → Nat} (more : ∀ p, ∃ n, v p = u p + 2*n)
    (full : Full (move f head next u)) : Full (move f head next v) := by
  have le (p) : u p ≤ v p := by obtain ⟨n,h⟩ := more p; omega
  let embed := inclusion (C := C) (B := B) le
  have sim (a : Domain C u × B) :
      Reach (move f head next v) (embed a) (embed (move f head next u a)) := by
    rcases a with ⟨i | ⟨p,⟨k,lt⟩⟩,b⟩
    · have eq : embed (move f head next u (.inl i,b)) =
          move f head next v (embed (.inl i,b)) := by
        cases e : f b i <;> simp [move,thread,enter,e,embed,inclusion]
      rw [eq]
      exact .step .refl
    · have t := le p
      by_cases small : k < u p
      · rw [next_site f head next p k b small]
        have e := next_site f head next (len := v) p k b (by omega)
        have r := Reach.step (f := move f head next v)
          (x := (.inr ⟨p,⟨k,by omega⟩⟩,b)) .refl
        rw [e] at r
        exact r
      · have eq : k = u p := by omega
        subst k
        obtain ⟨n,hn⟩ := more p
        have h := (pairs f head next turn (len := v) p b (u p) n (by omega)).step
        simp only [move,thread,show ¬u p + 2*n < v p by omega,↓reduceDIte] at h
        simp only [move,embed,inclusion,thread,Nat.lt_irrefl,↓reduceDIte]
        exact h
  have along (i j) : Reach (move f head next v) (embed i) (embed j) := by
    induction full i j with
    | refl => exact .refl
    | step _ ih => exact ih.trans (sim _)
  have before (x : Domain C v × B) : ∃ i, Reach (move f head next v) x (embed i) := by
    rcases x with ⟨i | ⟨p,k⟩,b⟩
    · exact ⟨(.inl i,b),.refl⟩
    · obtain ⟨j,d,h⟩ := to_core f head next p k b
      exact ⟨(.inl j,d),h⟩
  have later (x : Domain C v × B) : ∃ i, Reach (move f head next v) (embed i) x := by
    rcases x with ⟨i | ⟨p,k⟩,b⟩
    · exact ⟨(.inl i,b),.refl⟩
    · obtain ⟨d,h⟩ := from_start f head next turn p k b
      exact ⟨(start u p,d),h⟩
  intro i j
  obtain ⟨a,ha⟩ := before i
  obtain ⟨b,hb⟩ := later j
  exact ha.trans ((along a b).trans hb)

end Stretch

private theorem preserveH {u v : P → Nat} {c : Core C P L}
    (more : ∀ p, ∃ n, v p = u p + 2*n) (h : Full (c.thH u)) : Full (c.thH v) := by
  let f (_ : Unit) := c.H
  let a (_ : Unit) := c.headH
  have old : Full (move f a id u) := by
    rintro ⟨i,_⟩ ⟨j,_⟩
    induction h i j with
    | refl => exact .refl
    | step _ ih => exact ih.step
  have new := preserve f a id (fun _ => rfl) more old
  have proj {i j} (r : Reach (move f a id v) i j) : Reach (c.thH v) i.1 j.1 := by
    induction r with
    | refl => exact .refl
    | step _ ih => exact ih.step
  intro i j
  exact proj (new (i,()) (j,()))

private theorem preserveHJ {u v : P → Nat} {c : Core C P L}
    (more : ∀ p, ∃ n, v p = u p + 2*n)
    (h : Full (c.thH u)) (hj : Full (c.thH u ∘ c.thJ u)) :
    Full (c.thH v ∘ c.thJ v) := by
  let f := fun b : Bool => if b then c.J else c.H
  let a := fun b : Bool => if b then c.headJ else c.headH
  have old : Full (move f a (!·) u) := by
    have both (i j) : Reach (move f a (!·) u) (i,true) (j,true) := by
      induction hj i j with
      | refl => exact .refl
      | step _ ih => exact ih.step.step
    have toTrue (i : Domain C u × Bool) : ∃ j, Reach (move f a (!·) u) i (j,true) := by
      rcases i with ⟨i,_|_⟩
      · exact ⟨_,.step .refl⟩
      · exact ⟨i,.refl⟩
    rintro i ⟨j,_|_⟩ <;> obtain ⟨k,hk⟩ := toTrue i
    · obtain ⟨t,ht⟩ := full_surjective hj (c.thH u j)
      have e : c.thJ u t = j := full_injective h ht
      subst j
      exact (hk.trans (both k t)).step
    · exact hk.trans (both k j)
  have new := preserve f a (!·) Bool.not_not more old
  have proj {i j} (r : Reach (move f a (!·) v) (i,true) j) :
      Reach (c.thH v ∘ c.thJ v) i (if j.2 then j.1 else c.thH v j.1) := by
    induction r with
    | refl => exact .refl
    | @step z _ ih =>
      rcases z with ⟨z,_|_⟩
      · exact ih
      · exact ih.step
  intro i j
  exact proj (new (i,true) (j,true))


section Invariants
variable (f : C → C ⊕ P) (h : P → C) (len : P → Nat)

private def contract (i : C) := Sum.elim id h (f i)

private theorem at_head (u : Inv (thread len f h)) (p : P) (i : Fin (len p+1)) :
    u.val (.inr ⟨p,i⟩) = u.val (.inl (h p)) := by
  have eq := u.property (.inr ⟨p,i⟩)
  rw [← eq,thread]
  split
  · next lt => exact at_head u p ⟨i.val+1,by omega⟩
  · rfl
termination_by len p - i.val
decreasing_by omega

private def threadInv : Iso (Inv (thread len f h)) (Inv (contract f h)) where
  toFun u := ⟨fun i => u.val (.inl i),by
    intro i
    have eq := u.property (.inl i)
    cases e : f i with
    | inl j => simpa [contract,thread,e,enter] using eq
    | inr p =>
      rw [thread,e] at eq
      simpa only [contract,e,Sum.elim_inr] using (at_head f h len u p 0).symm.trans eq⟩
  invFun v := ⟨fun i => Sum.elim v.val (fun t => v.val (h t.1)) i,by
    rintro (i | ⟨p,k⟩)
    · have eq := v.property i
      cases e : f i <;> simpa [thread,e,enter,contract] using eq
    · rw [thread]
      split <;> rfl⟩
  left u := by
    apply Subtype.ext
    funext i
    rcases i with i | ⟨p,k⟩
    · rfl
    · exact (at_head f h len u p k).symm
  right _ := rfl

theorem thread_cycles (m : Lift.Cover C) (l : Lift.Cover P) (v : P → Nat)
    (inj : Function.Injective (close f h)) :
    Completion.cycles (thread v f h) (domainCover m l v).xs =
      Completion.cycles (thread len f h) (domainCover m l len).xs := by
  apply count_of_size _ _ (thread_bij m l v inj).1
  exact (inv_size _ _ (thread_bij m l len inj).1).congr
    ((threadInv f h len).trans (threadInv f h v).symm)
end Invariants

private noncomputable def plusSix (u : A → Nat) (a i : A) :=
  if i = a then u i + 6 else u i

private theorem plusSix_size (l : Lift.Cover A) (u : A → Nat) (a : A) :
    (stringCover l (plusSix u a)).xs.length = (stringCover l u).xs.length + 6 := by
  simp only [stringCover,List.length_flatMap,List.length_map,List.length_finRange]
  have aux (xs : List A) (hd : xs.Nodup) :
      (xs.map (fun p => plusSix u a p + 1)).sum =
        (xs.map (fun p => u p + 1)).sum + if a ∈ xs then 6 else 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h := List.nodup_cons.mp hd
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih h.2]
      by_cases e : x = a
      · subst x
        simp only [plusSix,ite_true,List.mem_cons,true_or,h.1,ite_false]
        omega
      · simp only [plusSix,e,ite_false,List.mem_cons,Ne.symm e,false_or]
        omega
  simpa only [l.all,ite_true] using aux l.xs l.nodup

namespace Wiring
variable {c : Core C P L} {π : Lift.Perm P} {delay : P → Fin 3} {extra : Nat}
    (w : Wiring c π delay extra)

private theorem longer (p : P) (q : Bank P) :
    ∃ n, plusSix w.len (one p) q = w.len q + 2*n := by
  unfold plusSix
  split
  · exact ⟨3,rfl⟩
  · exact ⟨0,rfl⟩

/-- Subdivide the first bank at p. The old allowance grows by six and
the lengths of all the other strings remain unchanged. -/
noncomputable def pad (p : P) : Wiring c π delay (extra+6) where
  plan := w.plan
  len := plusSix w.len (one p)
  ok := w.ok
  bounded := by
    intro b
    have := w.bounded b
    unfold plusSix
    split <;> omega
  routed := w.routed
  residues := by
    intro d
    rw [← w.residues d]
    apply Fin.ext
    simp only [duration,Fin.val_ofNat,plusSix,one,two,three,Sum.inl.injEq,
      reduceCtorEq,ite_false]
    split <;> omega
  fullH := preserveH (w.longer p) w.fullH
  fullHJ := preserveHJ (w.longer p) w.fullH w.fullHJ

theorem pad_plan (p : P) : (w.pad p).plan = w.plan := rfl

theorem pad_len (p : P) (b : Bank P) :
    (w.pad p).len b = if b = one p then w.len b + 6 else w.len b := by
  by_cases e : b = one p <;> simp [pad,plusSix,e]

theorem pad_duration (p d : P) :
    duration (w.pad p).plan (w.pad p).len d =
      duration w.plan w.len d + if d = p then 6 else 0 := by
  simp only [duration,pad_plan,pad_len,one,two,three,reduceCtorEq,ite_false,Sum.inl.injEq]
  by_cases e : d = p <;> simp [e] <;> omega

theorem pad_residues (p d : P) :
    Fin.ofNat 3 (duration (w.pad p).plan (w.pad p).len d) =
      Fin.ofNat 3 (duration w.plan w.len d) :=
  ((w.pad p).residues d).trans (w.residues d).symm

variable (m : Lift.Cover C) (l : Lift.Cover P) (i : C)

theorem pad_size (p : P) :
    ((w.pad p).partition m l i).l.xs.length = (w.partition m l i).l.xs.length + 6 := by
  change (siteCover m l (plusSix w.len (one p))).xs.length =
    (siteCover m l w.len).xs.length + 6
  simp only [siteCover,domainCover,GraphSAT.combine_length,plusSix_size,Nat.add_assoc]

theorem pad_K (p : P) : (w.pad p).K l = w.K l + 6 := by
  simp only [K,overhead,pad,plusSix_size]
  omega

theorem pad_J (p : P) :
    Completion.cycles ((w.pad p).partition m l i).J.f ((w.pad p).partition m l i).l.xs =
      Completion.cycles (w.partition m l i).J.f (w.partition m l i).l.xs :=
  thread_cycles _ _ w.len (wideCover m l) (bankCover l) (w.pad p).len
    (w.ok.relay_good w.plan).jinj

#print axioms pad
#print axioms pad_plan
#print axioms pad_len
#print axioms pad_duration
#print axioms pad_residues
#print axioms pad_size
#print axioms pad_K
#print axioms pad_J
end Wiring
end Count.Profile.Routing
