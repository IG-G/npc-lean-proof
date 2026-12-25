import ProfilePhysicalTracks

/-! The target C fixes the whites and subdivides J. Numbering transports
invariants by restriction along the bijection of physical labels. -/
namespace Count.Profile
open Lift Lift.Point
variable {I : Type}

namespace Physical
variable (s : Chart I)

abbrev White := I × Fin s.L → Bool
abbrev Rows := White s × White s × White s

private def spread (v : Rows s × Inv s.J.f) : Point s → Bool
  | A i | Point.D i | Z i | GA i _ _ | GD i _ _ | GZ i _ _ => v.2.val i
  | FA i k t => v.1.1 (i,⟨k,t⟩)
  | FD i k t => v.1.2.1 (i,⟨k,t⟩)
  | FZ i k t => v.1.2.2 (i,⟨k,t⟩)

private theorem spread_inv (v : Rows s × Inv s.J.f) (a : Point s) :
    spread s v (s.C a) = spread s v a := by
  cases a with
  | GA i k h | GD i k h =>
    by_cases next : k+1 < s.h i <;> simp [Chart.C,spread,next]
  | GZ i k h =>
    by_cases next : k < s.h i <;> simp [Chart.C,spread,next,v.2.property]
  | _ => rfl

variable (f : Inv s.C)

private theorem ga (i : I) (k : Nat) (t : k < s.h i) :
    f.val (GA i k t) = f.val (A i) := by
  induction k with
  | zero => exact f.property (A i)
  | succ k ih =>
    have step := f.property (GA i k (by omega))
    simpa only [Chart.C,dite_eq_left t,ih] using step

private theorem blackD (i : I) : f.val (Point.D i) = f.val (A i) := by
  have := s.greenPos i
  have step := f.property (GA i (s.h i - 1) (by omega))
  simpa only [Chart.C,dite_eq_right (show ¬ s.h i - 1 + 1 < s.h i by omega),ga s f]
    using step

private theorem gd (i : I) (k : Nat) (t : k < s.h i) :
    f.val (GD i k t) = f.val (A i) := by
  induction k with
  | zero => exact (f.property (Point.D i)).trans (blackD s f i)
  | succ k ih =>
    have step := f.property (GD i k (by omega))
    simpa only [Chart.C,dite_eq_left t,ih] using step

private theorem blackZ (i : I) : f.val (Z i) = f.val (A i) := by
  have := s.greenPos i
  have step := f.property (GD i (s.h i - 1) (by omega))
  simpa only [Chart.C,dite_eq_right (show ¬ s.h i - 1 + 1 < s.h i by omega),gd s f]
    using step

private theorem gz (i : I) (k : Nat) (t : k ≤ s.h i) :
    f.val (GZ i k t) = f.val (A i) := by
  induction k with
  | zero => exact (f.property (Z i)).trans (blackZ s f i)
  | succ k ih =>
    have step := f.property (GZ i k (by omega))
    simpa only [Chart.C,dite_eq_left (show k < s.h i by omega),ih] using step

private theorem next (i : I) : f.val (A (s.J.f i)) = f.val (A i) := by
  have step := f.property (GZ i (s.h i) (Nat.le_refl _))
  simpa [Chart.C,gz s f] using step

end Physical

open Physical

/-- All Boolean choices on C come from three white tracks and J. -/
def targetIso (s : Chart I) : Iso (Inv s.C) (Rows s × Inv s.J.f) where
  toFun f := ((fun t => f.val (FA t.1 t.2.val t.2.isLt),
               fun t => f.val (FD t.1 t.2.val t.2.isLt),
               fun t => f.val (FZ t.1 t.2.val t.2.isLt)),
              ⟨fun i => f.val (A i),Physical.next s f⟩)
  invFun v := ⟨spread s v,spread_inv s v⟩
  left f := by
    apply Subtype.ext
    funext a
    cases a with
    | D i => exact (blackD s f i).symm
    | Z i => exact (blackZ s f i).symm
    | GA i k t => exact (ga s f i k t).symm
    | GD i k t => exact (gd s f i k t).symm
    | GZ i k t => exact (gz s f i k t).symm
    | _ => rfl
  right _ := rfl

variable {p : Perm I} {n : Nat} (b : Numbering p n)

/-- Transport a Boolean invariant along a physical numbering. -/
def tableIso (u : Fin n → Fin n) (v : I → I)
    (commute : ∀ i, b.point (u i) = v (b.point i)) : Iso (Inv u) (Inv v) where
  toFun f := ⟨fun i => f.val (b.rank i),fun i => by
    have e := commute (b.rank i)
    rw [b.getRank] at e
    simp only [← e,b.rankGet,f.property]⟩
  invFun f := ⟨fun i => f.val (b.point i),fun i => by simp only [commute,f.property]⟩
  left f := Subtype.ext (funext fun i => congrArg f.val (b.rankGet i))
  right f := Subtype.ext (funext fun i => congrArg f.val (b.getRank i))

#print axioms targetIso
#print axioms tableIso
end Count.Profile
