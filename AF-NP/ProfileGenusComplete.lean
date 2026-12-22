import ProfileMember
import ProfileTimeTwo

/-! The exact and lower-bound tests share a reduction. Its first
coefficient is always positive. For the upper-bound test the two
selector inputs are exchanged, so the second coefficient is always
positive. Thus all three reductions produce reachable physical tables. -/
namespace Count.Profile
open TreeTime TapeBridge Reduction

private theorem sat_iff_pos (a : Net) :
    a.network.Sat ↔ 0 < card (Labellings a) := by
  obtain ⟨l,len⟩ := size_net a
  rw [← len]
  constructor
  · rintro ⟨v,hv⟩
    exact List.length_pos_of_mem (l.all ⟨v,hv⟩)
  · intro h
    obtain ⟨v,_⟩ := List.exists_mem_of_length_pos h
    exact ⟨v.val,v.property⟩

private theorem reached_of_pos {t : Target} {j : Nat} (p : 0 < coeff t j) :
    Reached t.table := by
  obtain ⟨l,len⟩ := coeff_size t j
  obtain ⟨x,_⟩ := List.exists_mem_of_length_pos (len.symm ▸ p : 0 < l.xs.length)
  exact ⟨x.val.val,x.val.property⟩

theorem genus_upper_reduction {L : Bits → Prop} (h : Recognized L) :
    ∃ (t : Bits → Target) (i : Bits → Nat), Writes (fun w => indexed (t w) (i w)) ∧
      ∀ w, Reached (t w).table ∧
        (L w ↔ genusTest Eq (indexed (t w) (i w))) ∧
        (L w ↔ genusTest (· ≥ ·) (indexed (t w) (i w))) := by
  obtain ⟨a,ha,ok⟩ := of_tape h
  obtain ⟨t,B,E,ht,hB,_,_,spec⟩ :=
    Emit.two (fun _ => Selector.unit) a (P.const word Selector.unit.code) ha
  have out := frame_time ht (Count.bits_time (fun w => B w + 1) hB.succ)
  refine ⟨t,fun w => B w + 1,write_word _ out,?_⟩
  intro w
  have pair := (spec w).2
  have p : 0 < 6*2^(E w) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have pos : 0 < coeff (t w) (B w) := by
    rw [pair.first,Selector.unit_card,Nat.mul_one]
    exact p
  have iff := (ok w).trans (sat_iff_pos (a w))
  refine ⟨reached_of_pos pos,?_,?_⟩
  · rw [genusTest_on]
    simpa only [exists_eq_left] using iff.trans (pair.extrema p).1.symm
  · rw [genusTest_on]
    exact iff.trans (pair.extrema p).2.1.symm

theorem genus_lower_reduction {L : Bits → Prop} (h : Recognized L) :
    ∃ (t : Bits → Target) (i : Bits → Nat), Writes (fun w => indexed (t w) (i w)) ∧
      ∀ w, Reached (t w).table ∧ (L w ↔ genusTest (· ≤ ·) (indexed (t w) (i w))) := by
  obtain ⟨a,ha,ok⟩ := of_tape h
  obtain ⟨t,B,E,ht,hB,_,_,spec⟩ :=
    Emit.two a (fun _ => Selector.unit) ha (P.const word Selector.unit.code)
  refine ⟨t,B,write_word _ (frame_time ht (Count.bits_time B hB)),?_⟩
  intro w
  have pair := (spec w).2
  have p : 0 < 6*2^(E w) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have pos : 0 < coeff (t w) (B w+1) := by
    rw [pair.second,Selector.unit_card,Nat.mul_one]
    exact p
  refine ⟨reached_of_pos pos,?_⟩
  rw [genusTest_on]
  exact ((ok w).trans (sat_iff_pos (a w))).trans (pair.extrema p).2.2.symm

theorem genusTest_eq_complete : Complete (genusTest Eq) := by
  refine ⟨genusTest_eq,?_⟩
  intro L h
  obtain ⟨t,i,f,ok⟩ := genus_upper_reduction h
  exact ⟨_,f,fun w => (ok w).2.1⟩

theorem genusTest_ge_complete : Complete (genusTest (· ≥ ·)) := by
  refine ⟨genusTest_ge,?_⟩
  intro L h
  obtain ⟨t,i,f,ok⟩ := genus_upper_reduction h
  exact ⟨_,f,fun w => (ok w).2.2⟩

theorem genusTest_le_complete : Complete (genusTest (· ≤ ·)) := by
  refine ⟨genusTest_le,?_⟩
  intro L h
  obtain ⟨t,i,f,ok⟩ := genus_lower_reduction h
  exact ⟨_,f,fun w => (ok w).2⟩

#print axioms genus_upper_reduction
#print axioms genus_lower_reduction
#print axioms genusTest_eq_complete
#print axioms genusTest_ge_complete
#print axioms genusTest_le_complete
end Count.Profile
