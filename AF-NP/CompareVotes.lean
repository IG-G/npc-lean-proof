import CountComplete

/-!
A leading bit chooses the first test or the complement of the second.
Counting the two branches gives an identity valid even for empty tails.
-/
namespace Count.Compare

abbrev Accepting (test : List Bool → List Bool → Bool) (w : List Bool) (n : Nat) :=
  {z : Fin n → Bool // test w (List.ofFn z) = true}

def vote (test : List Bool → List Bool → Bool) (w z : List Bool) : Bool :=
  if z.headD false then !(test (true :: w) z.tail) else test (false :: w) z.tail

private theorem size_sum {A B : Type} {a b : Nat} (h : Size A a) (k : Size B b) :
    Size (A ⊕ B) (a+b) := by
  obtain ⟨l,rfl⟩ := h
  obtain ⟨r,rfl⟩ := k
  exact ⟨_,GraphSAT.combine_length l r⟩

-- Each tail occurs once, either as rejected or as accepted.
private def partition (A : Type) (p : A → Bool) :
    Iso ({x // p x = false} ⊕ {x // p x = true}) A where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := if h : p x = true then .inr ⟨x,h⟩ else .inl ⟨x,Bool.eq_false_iff.mpr h⟩
  left := by
    rintro (⟨x,h⟩ | ⟨x,h⟩) <;> simp [h]
  right := by
    intro x
    split <;> rfl

private def cons {n : Nat} (b : Bool) (z : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cases b z

private def branches (test : List Bool → List Bool → Bool) (w : List Bool) (n : Nat) :
    Iso (Accepting test (false :: w) n ⊕
      {z : Fin n → Bool // test (true :: w) (List.ofFn z) = false})
      (Accepting (vote test) w (n+1)) where
  toFun
    | .inl x => ⟨cons false x.val,by rw [List.ofFn_succ]; exact x.property⟩
    | .inr x => ⟨cons true x.val,by
        rw [List.ofFn_succ]
        change (!test (true :: w) (List.ofFn x.val)) = true
        rw [x.property]; rfl⟩
  invFun x :=
    if h : x.val 0 = true then .inr ⟨fun i => x.val i.succ,by
      simpa [List.ofFn_succ,vote,h] using x.property⟩
    else .inl ⟨fun i => x.val i.succ,by
      simpa [List.ofFn_succ,vote,h] using x.property⟩
  left := by
    rintro (x | x) <;> rfl
  right := by
    intro x
    have eta : cons (x.val 0) (fun i => x.val i.succ) = x.val := by
      funext i
      cases i using Fin.cases <;> rfl
    by_cases h : x.val 0 = true
    · rw [dite_eq_left h]
      rw [h] at eta
      exact Subtype.ext eta
    · rw [dite_eq_right h]
      rw [Bool.eq_false_iff.mpr h] at eta
      exact Subtype.ext eta

theorem vote_count (test : List Bool → List Bool → Bool) (w : List Bool) (n : Nat) :
    card (Accepting (vote test) w (n+1)) + card (Accepting test (true :: w) n) =
      card (Accepting test (false :: w) n) + 2^n := by
  have all : Size (Fin n → Bool) (2^n) := (size_fin n).arr ⟨GraphSlots.bits,rfl⟩
  let first := all.part (fun z => test (false :: w) (List.ofFn z) = true)
  let p (z : Fin n → Bool) := test (true :: w) (List.ofFn z)
  let no := all.part (fun z => p z = false)
  let yes := all.part (fun z => p z = true)
  have eq := ((size_sum no yes).congr (partition _ p)).eq
  rw [((size_sum first no).congr (branches test w n)).eq,Nat.add_assoc]
  exact congrArg (Nat.add _) (eq.symm.trans all.eq)

#print axioms vote_count
end Count.Compare
