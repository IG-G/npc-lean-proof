import CountEquivalence
import CountMember
import CountFactor

/-! The value of the counting problem is specified by the ordinary parser.
An unfinished word, empty table or invalid permutation has count zero. -/
namespace Count
open TreeTime TapeBridge Reduction

noncomputable def multiplicity (w : Bits) : Nat :=
  match Binary.parse w with
  | none => 0
  | some c => card (RowSol c)

theorem rows_size (c : List Nat) : Size (RowSol c) (card (RowSol c)) := by
  let a := memberCNF c
  have s := (size_net a.net).congr ((memberIso c).trans (cnfIso a)).symm
  rw [s.eq]
  exact s

theorem rows_positive (c : List Nat) : 0 < card (RowSol c) ↔ Member c := by
  obtain ⟨l,len⟩ := rows_size c
  rw [← len]
  constructor
  · intro pos
    let x := l.xs[0]'pos
    refine ⟨c.length,x.property.1,x.val,List.ext_getElem (by simp) ?_⟩
    intro i hi _
    rw [List.getElem_ofFn]
    exact x.property.2 ⟨i,hi⟩
  · rintro ⟨n,h,r,e⟩
    have length : c.length = n := by rw [e,List.length_ofFn]
    subst n
    have eq (i : Fin c.length) :
        c[i.val] = (r.f (r.f (Lift.physical (r.f i)))).val :=
      ((List.ext_getElem_iff.mp e).2 i.val i.isLt (by simp)).trans (List.getElem_ofFn _)
    exact List.length_pos_of_mem (l.all ⟨r,h,eq⟩)

theorem positive_iff (w : Bits) : 0 < multiplicity w ↔ Problem w := by
  cases h : Binary.parse w <;> simp [multiplicity,Problem,h,rows_positive]

theorem on_target (t : Target) :
    multiplicity (Binary.encode (tableEntries t)) =
      card (Lift.Solutions t.table.f Lift.physical) := by
  rw [multiplicity,Binary.parse_encode]
  exact (printed_size t).eq

/-- The saturated decoder preserves the count, including on malformed inputs. -/
theorem decode_count (w : Bits) : card (RowSol (Binary.decode w)) = multiplicity w := by
  by_cases yes : Problem w
  · obtain ⟨c,read,valid⟩ := yes
    obtain ⟨r,g,v⟩ := (member_iff c).mp valid
    rw [Binary.decode_parse read (rows_bounded v).2.2.2.2,multiplicity,read]
  · have one := mt ((rows_positive (Binary.decode w)).trans (Binary.language w)).mp yes
    have two := mt (positive_iff w).mp yes
    omega

theorem membership : SharpP multiplicity := by
  let a (w : Bits) := memberCNF (Binary.decode w)
  have gen : P word (fun w => (a w).code) := member_time.pull Binary.decode Binary.decode_time
  apply NetworkCount.sharp
  refine ⟨fun w => (a w).net,CNF.emit a gen,fun w => ?_⟩
  rw [← decode_count]
  exact (rows_size _).congr ((memberIso _).trans (cnfIso _))

#print axioms rows_size
#print axioms positive_iff
#print axioms on_target
#print axioms decode_count
#print axioms membership
end Count
