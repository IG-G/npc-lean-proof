import ProfilePhysicalTarget

/-! Section 192. Compute the cycle counts before and after the canonical
numbering and recover the physical genus from the two small cube counts. -/
namespace Count.Profile
open Lift
variable {I : Type}

private theorem cube_inj {f : I → I} (h : Function.Injective f) :
    Function.Injective (cube f) := h.comp (h.comp h)

theorem target_cycles (s : Chart I) (l : Cover I) :
    Completion.cycles s.C (s.cover l).xs =
      3 * l.xs.length * s.L + Completion.cycles s.J.f l.xs := by
  apply count_of_size (s.cover l) s.C s.target.inj
  have hi : Size I l.xs.length := ⟨l,rfl⟩
  have hw : Size (Physical.White s) (2^(l.xs.length*s.L)) :=
    (hi.prod (size_fin s.L)).arr ⟨GraphSlots.bits,rfl⟩
  have total := ((hw.prod (hw.prod hw)).prod
    (inv_size l s.J.f s.J.inj)).congr (targetIso s).symm
  rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add] at total
  rw [Nat.mul_assoc,show 3*(l.xs.length*s.L) =
    l.xs.length*s.L+(l.xs.length*s.L+l.xs.length*s.L) by omega]
  exact total

section
variable (H J : Perm I) (part : I → Nat) (m : Nat) (hm : 0 < m)
  (x : Partitions H J part) (l : Cover I)

theorem lift_cycles :
    Completion.cycles (liftSolution H J part m hm x).val.f ((encode H J part m hm).cover l).xs =
      Completion.cycles x.val.f l.xs + Completion.cycles (x.val.f ∘ H.f) l.xs := by
  apply count_of_size _ _ (liftSolution H J part m hm x).val.inj
  rw [Nat.pow_add]
  exact ((inv_size l x.val.f x.val.inj).prod
    (inv_size l _ (x.val.inj.comp H.inj))).congr (liftIso H J part m hm x).symm

theorem lift_cube_cycles :
    Completion.cycles (cube (liftSolution H J part m hm x).val.f)
        ((encode H J part m hm).cover l).xs =
      Completion.cycles (cube x.val.f) l.xs + Completion.cycles (cube (x.val.f ∘ H.f)) l.xs := by
  apply count_of_size _ _ (cube_inj (liftSolution H J part m hm x).val.inj)
  rw [Nat.pow_add]
  exact ((inv_size l _ (cube_inj x.val.inj)).prod
    (inv_size l _ (cube_inj (x.val.inj.comp H.inj)))).congr (liftCubeIso H J part m hm x).symm

end

section
variable {n : Nat} {p : Perm I} (b : Numbering p n) (q : Perm I) (l : Cover I)

theorem table_cycles :
    Completion.cycles (b.table q).f (Cover.fin n).xs = Completion.cycles q.f l.xs := by
  apply count_of_size _ _ (b.table q).inj
  exact (inv_size l _ q.inj).congr (tableIso b _ _ (b.reads q)).symm

theorem table_cube_cycles :
    Completion.cycles (cube (b.table q).f) (Cover.fin n).xs =
      Completion.cycles (cube q.f) l.xs := by
  apply count_of_size _ _ (cube_inj (b.table q).inj)
  exact (inv_size l _ (cube_inj q.inj)).congr
    (tableIso b (cube (b.table q).f) (cube q.f) (by intro i; simp only [cube,b.reads])).symm

end

variable [DecidableEq I]

theorem output_cycles (s : Chart I) (l : Cover I) (a : I)
    (hj : Full (fun i => s.H.f (s.J.f i))) :
    Completion.cycles (s.output l a hj).f (Cover.fin _).xs =
      3 * l.xs.length * s.L + Completion.cycles s.J.f l.xs :=
  (table_cycles (s.numbering l a hj) s.target (s.cover l)).trans (target_cycles s l)

variable (H J : Perm I) (part : I → Nat) (m : Nat) (hm : 0 < m)
  (x : Partitions H J part) (l : Cover I) (a : I) (hj : Full (fun i => H.f (J.f i)))

theorem numbered_cycles :
    Completion.cycles (numberedSolution H J part m hm l a hj x).val.f (Cover.fin _).xs =
      Completion.cycles x.val.f l.xs + Completion.cycles (x.val.f ∘ H.f) l.xs :=
  let s := encode H J part m hm
  let R := (liftSolution H J part m hm x).val
  (table_cycles (s.numbering l a hj) R (s.cover l)).trans (lift_cycles H J part m hm x l)

theorem numbered_cube_cycles :
    Completion.cycles (cube (numberedSolution H J part m hm l a hj x).val.f) (Cover.fin _).xs =
      Completion.cycles (cube x.val.f) l.xs + Completion.cycles (cube (x.val.f ∘ H.f)) l.xs :=
  let s := encode H J part m hm
  let R := (liftSolution H J part m hm x).val
  (table_cube_cycles (s.numbering l a hj) R (s.cover l)).trans
    (lift_cube_cycles H J part m hm x l)

/-- The genus convention on labelled permutation tables. -/
noncomputable def genus {n : Nat} (C R : Perm (Fin n)) : Nat :=
  (n+1-Completion.cycles C.f (Cover.fin n).xs-
    Completion.cycles (cube R.f) (Cover.fin n).xs)/2

/-- The public offset, still defined when the fibre is empty. -/
def offset (n m L cj K T k : Nat) : Nat :=
  (n+1+12*k-(3*m*L+cj+K+468*T))/2

omit [DecidableEq I] in
private theorem capacity (s : Chart I) (c : Cover I) :
    3*c.xs.length*s.L + 4*c.xs.length ≤ (s.cover c).xs.length := by
  rw [s.degree]
  generalize c.xs = xs
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_mul]
    omega

omit [DecidableEq I] in
private theorem cycle_bound (f : I → I) (xs : List I) :
    Completion.cycles f xs ≤ xs.length := by
  classical
  induction xs with
  | nil => simp [Completion.cycles]
  | cons i xs ih =>
    rw [List.length_cons,Completion.cycles]
    split <;> omega

/-- Equation (2) of the realization theorem implies the prescribed shift
of the physical genus. The size of x³ alone ensures that subtraction
in the public offset never truncates on a nonempty fibre. -/
theorem numbered_genus (K T k score : Nat)
    (hx : Completion.cycles (cube x.val.f) l.xs = K+284*T)
    (hy : Completion.cycles (cube (x.val.f ∘ H.f)) l.xs + 12*k + 2*score = 184*T) :
    let s := encode H J part m hm
    genus (s.output l a hj) (numberedSolution H J part m hm l a hj x).val =
      offset (s.cover l).xs.length l.xs.length s.L (Completion.cycles J.f l.xs) K T k + score := by
  dsimp only [genus,offset]
  rw [output_cycles (encode H J part m hm) l a hj,numbered_cube_cycles H J part m hm x l a hj]
  have room := capacity (encode H J part m hm) l
  have xbound := cycle_bound (cube x.val.f) l.xs
  have jbound := cycle_bound J.f l.xs
  rw [show (encode H J part m hm).J = J from rfl]
  omega

#print axioms lift_cycles
#print axioms lift_cube_cycles
#print axioms target_cycles
#print axioms numbered_cycles
#print axioms numbered_cube_cycles
#print axioms output_cycles
#print axioms numbered_genus
end Count.Profile
