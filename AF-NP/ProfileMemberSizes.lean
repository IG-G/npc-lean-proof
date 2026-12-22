import ProfileMemberCycles

/-! Count assignments of an arbitrary ticket type to the points of a
fibre by partitioning according to their exact genus. -/
namespace Count.Profile.Member
open TreeTime TapeBridge Reduction

private theorem sum_size {A B : Type} {a b : Nat} (h : Size A a) (k : Size B b) :
    Size (A ⊕ B) (a+b) := by
  obtain ⟨l,rfl⟩ := h
  obtain ⟨r,rfl⟩ := k
  exact ⟨_,GraphSAT.combine_length l r⟩

private theorem size_levels {Z : Type} (g : Z → Nat) (m : Nat → Nat)
    (level : ∀ j, Size {z // g z = j} (m j)) (n : Nat) :
    Size {z // g z < n} ((List.range n).map m).sum := by
  induction n with
  | zero => exact empty_size (fun y => Nat.not_lt_zero _ y.property)
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero]
    apply (sum_size ih (level n)).congr
    let join : {z // g z < n} ⊕ {z // g z = n} → {z // g z < n+1} :=
      Sum.elim (fun y => ⟨y.val,Nat.lt_succ_of_lt y.property⟩)
        (fun y => ⟨y.val,Nat.lt_succ_of_le (Nat.le_of_eq y.property)⟩)
    refine Iso.ofBijective join ⟨?_,?_⟩
    · rintro (x|x) (y|y) h <;>
        have eq : x.val = y.val := congrArg (fun z : {z // g z < n+1} => z.val) h
      · exact congrArg Sum.inl (Subtype.ext eq)
      · exact (Nat.ne_of_lt x.property ((congrArg g eq).trans y.property)).elim
      · exact (Nat.ne_of_lt y.property ((congrArg g eq.symm).trans x.property)).elim
      · exact congrArg Sum.inr (Subtype.ext eq)
    · rintro ⟨z,hz⟩
      by_cases h : g z < n
      · exact ⟨.inl ⟨z,h⟩,rfl⟩
      · exact ⟨.inr ⟨z,by omega⟩,rfl⟩

def Witnesses (t : Target) (ok : Nat → Bits → Prop) :=
  {y : Fibre t × Bits // ok (genus t.table y.1.val) y.2}

theorem size_witnesses (t : Target) (ok : Nat → Bits → Prop) (w : Nat → Nat)
    (hw : ∀ j, Size {z // ok j z} (w j)) :
    Size (Witnesses t ok) (tally t w) := by
  let g (y : Witnesses t ok) := genus t.table y.val.1.val
  have level (j : Nat) : Size {y // g y = j} (coeff t j * w j) := by
    apply ((coeff_size t j).prod (hw j)).congr
    refine ⟨fun y => ⟨⟨(y.1.val,y.2.val),?_⟩,y.1.property⟩,
      fun z => (⟨z.val.val.1,z.property⟩,⟨z.val.val.2,?_⟩),fun _ => rfl,fun _ => rfl⟩
    · dsimp only
      rw [y.1.property]
      exact y.2.property
    · exact Eq.mp (congrArg (fun n => ok n z.val.val.2) z.property) z.val.property
  have h := size_levels g _ level (t.degree+1)
  apply h.congr
  exact ⟨Subtype.val,fun y => ⟨y,Nat.lt_succ_of_le
    (by have := genus_exact t.positive t.table y.val.1; dsimp only [g]; omega)⟩,
      fun _ => rfl,fun _ => rfl⟩

def issued (t : Target) (ok : Nat → Bits → Prop) (z : Bits) : Prop :=
  ∃ r : Target, ∃ u, frame (printed r) u = z ∧ forward r = t ∧ ok (score r) u

theorem issued_iff (t : Target) (ok : Nat → Bits → Prop) (z : Bits) :
    issued t ok z ↔ ∃ y : Witnesses t ok, frame (printed (raw t y.val.1)) y.val.2 = z := by
  constructor
  · rintro ⟨r,u,h,eq,hu⟩
    obtain ⟨x,rfl⟩ := raw_surj eq
    rw [score_raw] at hu
    exact ⟨⟨(x,u),hu⟩,h⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,_,rfl,forward_raw _ _,by rw [score_raw]; exact y.property⟩

theorem size_issued (t : Target) (ok : Nat → Bits → Prop) (w : Nat → Nat)
    (hw : ∀ j, Size {z // ok j z} (w j)) :
    Size {z // issued t ok z} (tally t w) := by
  apply (size_witnesses t ok w hw).congr
  let emit (y : Witnesses t ok) : {z // issued t ok z} :=
    ⟨frame (printed (raw t y.val.1)) y.val.2,(issued_iff _ _ _).mpr ⟨y,rfl⟩⟩
  refine Iso.ofBijective emit ⟨?_,?_⟩
  · intro x y he
    have eq := frame_inj (show frame (printed (raw t x.val.1)) x.val.2 =
      frame (printed (raw t y.val.1)) y.val.2 from congrArg Subtype.val he)
    exact Subtype.ext (Prod.ext (raw_inj _ (Code.printed_inj eq.1)) eq.2)
  · intro z
    obtain ⟨y,h⟩ := (issued_iff _ _ _).mp z.property
    exact ⟨y,Subtype.ext h⟩

#print axioms size_issued
end Count.Profile.Member
