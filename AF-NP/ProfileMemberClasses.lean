import ProfileMemberVerify

/-! Transfer from valid-input multiplicities to complexity classes on
all words. Comparisons use counts 0 and 1 on malformed inputs. The gap
function itself uses zero for both counts there. -/
namespace Count.Profile.Member
open TreeTime TapeBridge Reduction Compare
variable {A : Type} {s : Code A} {a b : A → Nat} {e : A → TreeTime.D}

def Tickets.cast (v : Tickets e a) (eq : ∀ x, a x = b x) : Tickets e b :=
  (funext eq : a = b) ▸ v

theorem Tickets.compare (u : Tickets s.src a) (v : Tickets s.src b)
    (r : Relation) (bad : ¬r 0 1) : ByCounts r (s.accept fun x => r (a x) (b x)) := by
  refine ⟨_,_,u.encoded false,v.encoded true,fun w => ?_⟩
  by_cases valid : ∃ x, s.put x = w
  · obtain ⟨x,rfl⟩ := valid
    rw [s.accept_put,s.on_put,s.on_put]
  · rw [s.invalid _ _ valid,s.invalid _ _ valid]
    exact ⟨fun ⟨x,h,_⟩ => (valid ⟨x,h⟩).elim,fun h => (bad h).elim⟩

theorem Tickets.gap (u : Tickets s.src a) (v : Tickets s.src b) (g : A → Int)
    (law : ∀ x, g x = (a x : Int) - b x) : GapP (s.total 0 g) := by
  refine ⟨_,_,u.encoded false,v.encoded false,fun w => ?_⟩
  by_cases valid : ∃ x, s.put x = w
  · obtain ⟨x,rfl⟩ := valid
    rw [s.on_put,s.on_put,s.on_put,law]
  · rw [s.invalid _ _ valid,s.invalid _ _ valid,s.invalid _ _ valid]
    rfl

theorem size_pos {U : Type} {n : Nat} (h : Size U n) : 0 < n ↔ Nonempty U := by
  obtain ⟨l,rfl⟩ := h
  exact ⟨fun p => ⟨(List.exists_mem_of_length_pos p).choose⟩,
    fun ⟨x⟩ => List.length_pos_iff.mpr (List.ne_nil_of_mem (l.all x))⟩

theorem Tickets.positive (u : Tickets s.src a) (p : A → Prop) (law : ∀ x, 0 < a x ↔ p x) :
    Recognized (s.accept p) := by
  obtain ⟨net,h,size⟩ := (u.encoded false).network
  refine (tape_iff_network _).mpr ⟨net,h,fun w => ?_⟩
  have eq : s.accept p w ↔ 0 < s.total 0 a w := by
    by_cases valid : ∃ x, s.put x = w
    · obtain ⟨x,rfl⟩ := valid
      rw [s.accept_put,s.on_put,law]
    · rw [s.invalid _ _ valid]
      exact ⟨fun ⟨x,h,_⟩ => (valid ⟨x,h⟩).elim,fun h => (Nat.not_lt_zero _ h).elim⟩
  refine eq.trans ((size_pos (size w)).trans ?_)
  exact ⟨fun ⟨x⟩ => ⟨x.val,x.property⟩,fun ⟨x,hx⟩ => ⟨⟨x,hx⟩⟩⟩

theorem tally_pos (t : Target) (w : Nat → Nat) :
    0 < tally t w ↔ ∃ j, 0 < w j ∧ 0 < coeff t j := by
  let ok (j : Nat) (z : Bits) := ∃ i : Fin (w j), bits i.val = z
  have count (j : Nat) : Size {z // ok j z} (w j) := by
    apply (size_fin (w j)).congr
    refine Iso.ofBijective (fun i => ⟨bits i.val,i,rfl⟩) ⟨?_,?_⟩
    · exact fun _ _ h => Fin.ext (bits_inj (congrArg Subtype.val h))
    · rintro ⟨z,i,rfl⟩
      exact ⟨i,rfl⟩
  rw [size_pos (size_witnesses t ok w count)]
  constructor
  · rintro ⟨⟨⟨x,z⟩,i,_⟩⟩
    exact ⟨genus t.table x.val,Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt,
      (size_pos (coeff_size _ _)).mpr ⟨⟨x,rfl⟩⟩⟩
  · rintro ⟨j,h,pos⟩
    obtain ⟨⟨x,rfl⟩⟩ := (size_pos (coeff_size t j)).mp pos
    exact ⟨⟨(x,bits 0),⟨0,h⟩,rfl⟩⟩

#print axioms Tickets.compare
#print axioms Tickets.gap
#print axioms Tickets.positive
#print axioms tally_pos
end Count.Profile.Member
