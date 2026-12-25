import PrintTable

/-!
Verification of raw lists of natural numbers for Section 189. Both
certificate tables are untrusted. The checker converts each list to
an array once and checks one equation and two inverse identities per row.
-/
namespace Reduction
open Lift

private def entry (xs : Array Nat) (i : Nat) : Nat := xs[i]?.getD xs.size

private theorem entry_read (xs : List Nat) (i : Nat) (h : i < xs.length) :
    entry xs.toArray i = xs[i] := by
  simp [entry, h]

private def predIndex (n i : Nat) := if i = 0 then n - 1 else i - 1

private abbrev Row (n : Nat) (c r back : Nat → Nat) (i : Nat) : Prop :=
  r i < n ∧ back i < n ∧ c i < n ∧
  back (r i) = i ∧ r (back i) = i ∧ c i = r (r (predIndex n (r i)))

/-- The order of the input list gives the physical numbering, starting at 0. -/
def verifyRows (c r back : List Nat) : Bool :=
  let n := c.length
  let target := c.toArray
  let forward := r.toArray
  let reverse := back.toArray
  decide (0 < n ∧ r.length = n ∧ back.length = n) &&
    (List.range n).all (fun i =>
      decide (Row n (entry target) (entry forward) (entry reverse) i))

private theorem accepted {c r back : List Nat} {n : Nat} (hc : c.length = n) :
    verifyRows c r back = true ↔
      (0 < n ∧ r.length = n ∧ back.length = n) ∧
      ∀ i, i < n → Row n (entry c.toArray) (entry r.toArray) (entry back.toArray) i := by
  simp only [verifyRows, hc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]

private theorem bounded {xs : List Nat} {n : Nat} (len : xs.length = n)
    (ok : ∀ i, i < n → entry xs.toArray i < n) :
    ∀ x ∈ xs, x < n := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  simpa only [entry_read xs i hi] using ok i (by omega)

/-- Acceptance itself bounds every row of both certificate tables and the target. -/
theorem rows_bounded {c r back : List Nat} (h : verifyRows c r back = true) :
    r.length = c.length ∧ back.length = c.length ∧
    (∀ x ∈ r, x < c.length) ∧ (∀ x ∈ back, x < c.length) ∧ (∀ x ∈ c, x < c.length) := by
  obtain ⟨⟨_,hr,hb⟩,ok⟩ := (accepted rfl).mp h
  exact ⟨hr,hb,bounded hr (fun i hi => (ok i hi).1),
    bounded hb (fun i hi => (ok i hi).2.1), bounded rfl (fun i hi => (ok i hi).2.2.1)⟩

private def entries {n : Nat} (f : Fin n → Fin n) : List Nat :=
  List.ofFn (fun i => (f i).val)

private theorem entries_read {n : Nat} (f : Fin n → Fin n) (i : Fin n) :
    entry (entries f).toArray i.val = (f i).val := by
  rw [entry_read _ _ (by simp [entries])]
  exact List.getElem_ofFn _

private theorem target_read (t : Target) (i : Fin t.degree) :
    entry (tableEntries t).toArray i.val = (t.table.f i).val :=
  entries_read t.table.f i

theorem rows_correct (t : Target) :
    Reached t.table ↔ ∃ r back, verifyRows (tableEntries t) r back = true := by
  constructor
  · rintro ⟨R,eq⟩
    refine ⟨entries R.f,entries R.g,(accepted (tableEntries_length t)).mpr ?_⟩
    refine ⟨⟨t.positive,List.length_ofFn,List.length_ofFn⟩,?_⟩
    intro k hk
    let i : Fin t.degree := ⟨k,hk⟩
    change Row _ _ _ _ i.val
    unfold Row
    rw [target_read t i, entries_read R.f i, entries_read R.g i,
      entries_read R.g (R.f i), entries_read R.f (R.g i)]
    refine ⟨(R.f i).isLt, (R.g i).isLt, (t.table.f i).isLt,
      congrArg Fin.val (R.left i), congrArg Fin.val (R.right i), ?_⟩
    change _ = entry _ (entry _ (physical (R.f i)).val)
    rw [entries_read R.f, entries_read R.f, eq]
  · rintro ⟨r,back,h⟩
    have ok := ((accepted (tableEntries_length t)).mp h).2
    let f (i : Fin t.degree) : Fin t.degree := ⟨_,(ok i.val i.isLt).1⟩
    let g (i : Fin t.degree) : Fin t.degree := ⟨_,(ok i.val i.isLt).2.1⟩
    let R : Perm (Fin t.degree) :=
      ⟨f,g,fun i => Fin.ext (ok i.val i.isLt).2.2.2.1,
        fun i => Fin.ext (ok i.val i.isLt).2.2.2.2.1⟩
    exact ⟨R,fun i => Fin.ext ((target_read t i).symm.trans (ok i.val i.isLt).2.2.2.2.2)⟩

/-- The unrestricted language on raw inputs. Positive degree is explicit.
The table is exactly the list of values of R² X R in physical order. -/
def Member (c : List Nat) : Prop :=
  ∃ n : Nat, 0 < n ∧ ∃ R : Perm (Fin n),
    c = List.ofFn (fun i => (R.f (R.f (physical (R.f i)))).val)

private def cyclePerm (n : Nat) : Perm (Fin n) where
  f := physical
  g i := ⟨if i.val + 1 < n then i.val + 1 else 0, by split <;> omega⟩
  left i := by apply Fin.ext; simp only [physical]; split <;> split <;> omega
  right i := by apply Fin.ext; simp only [physical]; split <;> split <;> omega

/-- On arbitrary input, acceptance forces a permutation table. -/
theorem member_iff (c : List Nat) :
    Member c ↔ ∃ r back, verifyRows c r back = true := by
  constructor
  · rintro ⟨n,pos,R,rfl⟩
    let t : Target := ⟨n,pos,R.comp (R.comp ((cyclePerm n).comp R))⟩
    exact (rows_correct t).mp ⟨R,fun _ => rfl⟩
  · rintro ⟨r,back,h⟩
    obtain ⟨⟨pos,_,_⟩,ok⟩ := (accepted rfl).mp h
    let f (i : Fin c.length) : Fin c.length := ⟨_,(ok i.val i.isLt).1⟩
    let g (i : Fin c.length) : Fin c.length := ⟨_,(ok i.val i.isLt).2.1⟩
    let R : Perm (Fin c.length) :=
      ⟨f,g,fun i => Fin.ext (ok i.val i.isLt).2.2.2.1,
        fun i => Fin.ext (ok i.val i.isLt).2.2.2.2.1⟩
    refine ⟨_,pos,R,List.ext_getElem (by simp) ?_⟩
    intro i hi _
    rw [List.getElem_ofFn, ← entry_read c i hi]
    exact (ok i hi).2.2.2.2.2

theorem member_print (t : Target) : Member (tableEntries t) ↔ Reached t.table :=
  (member_iff _).trans (rows_correct t).symm

#print axioms member_iff
#print axioms member_print
#print axioms verifyRows
#print axioms rows_bounded
#print axioms rows_correct

end Reduction
