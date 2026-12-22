import ProfileMemberClasses

/-! Complexity upper bounds in the ordinary binary tape model. The two
rational evaluation parameters are fixed. The genus threshold and both
parameters of the moment comparison are supplied in binary on the input. -/
namespace Count.Profile
open TreeTime TapeBridge Reduction Evaluation Compare
open scoped Classical

namespace Member

private theorem tally_one (t : Target) (i : Nat) :
    tally t (fun j => if j = i then 1 else 0) = coeff t i := by
  let f (j : Nat) := coeff t j * (if j = i then 1 else 0)
  have each (n : Nat) : ((List.range n).map f).sum = if i < n then coeff t i else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih]
      by_cases h : n = i
      · subst n
        simp [f]
      · simp [f,h,show i < n+1 ↔ i < n by omega]
  change ((List.range _).map f).sum = _
  rw [each]
  split
  · rfl
  · exact (coeff_cap _ _ (by omega)).symm

private theorem idx_target : P Code.idx.src (fun x => Code.table.src x.1) :=
  (Code.table.pair_time Code.number).fst

private theorem threshold :
    P (sample Code.idx) (fun x => word (bits x.1.2)) :=
  (Code.table.pair_time Code.number).snd.pull Prod.fst (P.arg (sample Code.idx)).fst

private theorem genus_bits (s : Code Target) :
    P (sample s) (fun x => word (bits x.2)) :=
  bits_time _ (P.arg (sample s)).snd

private theorem index_bits : P (sample Code.idx) (fun x => word (bits x.2)) :=
  bits_time _ (P.arg (sample Code.idx)).snd

private theorem index_eq : Test (sample Code.idx) (fun x => x.2 = x.1.2) :=
  (Test.same index_bits threshold).congr (fun _ => bits_inj.eq_iff)

private noncomputable def selected (r : Relation)
    (test : Test (sample Code.idx) (fun x => r x.2 x.1.2)) :
    Tickets Code.idx.src (fun x => tally x.1 (fun j => if r j x.2 then 1 else 0)) :=
  Tickets.totals (t := Prod.fst) idx_target ((Tickets.unit _).mask test)

private theorem existential (r : Relation)
    (test : Test (sample Code.idx) (fun x => r x.2 x.1.2)) : Recognized (genusTest r) := by
  apply (selected r test).positive
  intro x
  rw [tally_pos]
  exact exists_congr fun j => and_congr_left (fun _ => by by_cases h : r j x.2 <;> simp [h])

private noncomputable def multiplierTickets (a b : Nat) :
    Tickets (sample Code.table) (fun x => weight a b x.1.degree x.2) :=
  let h := P.arg (sample Code.table)
  (Tickets.power a h.snd).prod (Tickets.power b (minus (degree_time.pull Prod.fst h.fst) h.snd))

private theorem even_test : Test (sample Code.table) (fun x => x.2%2 = 0) := by
  have n : P (sample Code.table) (fun x => D.num x.2) := (P.arg (sample Code.table)).snd
  exact (eq_time n (times (P.const _ (D.num 2)) (half n))).congr (fun _ => by omega)

private noncomputable def evenTickets (d b : Nat) : Tickets Code.table.src (evenSum d b) :=
  (Tickets.totals (t := id) (P.arg Code.table.src)
    ((multiplierTickets d b).mask even_test)).cast fun t =>
      congrArg (tally t) (funext fun j => by by_cases h : j%2 = 0 <;> simp [h])

private noncomputable def oddTickets (d b : Nat) : Tickets Code.table.src (oddSum d b) :=
  (Tickets.totals (t := id) (P.arg Code.table.src)
    ((multiplierTickets d b).mask even_test.neg)).cast fun t =>
      congrArg (tally t) (funext fun j => by by_cases h : j%2 = 0 <;> simp [h])

private theorem moment_tally (t : Target) : tally t id = moment (coeff t) t.degree := by
  unfold tally moment
  exact congrArg List.sum (List.map_congr_left (fun j _ => Nat.mul_comm _ j))

private theorem mass_tally (t : Target) : tally t (fun _ => 1) = mass (coeff t) t.degree := by
  simp [tally,mass]

private noncomputable def momentTickets :
    Tickets Code.table.src (fun t => moment (coeff t) t.degree) :=
  (Tickets.totals (t := id) (P.arg Code.table.src)
    (Tickets.below (genus_bits Code.table))).cast moment_tally

private noncomputable def massTickets :
    Tickets Code.table.src (fun t => mass (coeff t) t.degree) :=
  (Tickets.totals (t := id) (P.arg Code.table.src)
    (Tickets.unit (sample Code.table))).cast mass_tally

end Member
open Member

theorem coefficient_member : SharpP coefficient := by
  have t : Tickets Code.idx.src (fun x => coeff x.1 x.2) :=
    (selected Eq index_eq).cast (fun x => by
      rw [← tally_one]
      exact congrArg (tally x.1) (funext fun j => by by_cases h : j = x.2 <;> simp [h]))
  exact t.encoded false

theorem value_member (a b : Nat) : SharpP (value a b) :=
  (Tickets.totals (t := id) (P.arg Code.table.src) (multiplierTickets a b)).encoded false

theorem signed_member (d b : Nat) : GapP (signed d b) :=
  (evenTickets d b).gap (oddTickets d b) _ (fun t => weighted_int t d b)

theorem signTest_member (r : Relation) (bad : ¬r 0 1) (d b : Nat) :
    ByCounts r (signTest r d b) :=
  (evenTickets d b).compare (oddTickets d b) r bad

theorem meanTest_member (r : Relation) (bad : ¬r 0 1) : ByCounts r (meanTest r) := by
  have pair := Code.table.pair_time (Code.number.prod Code.positive)
  have counts := (Code.number.pair_time Code.positive).pull Prod.snd pair.snd
  have a : P Code.rat.src (fun x => word (bits x.2.1)) := counts.fst
  have b : P Code.rat.src (fun x => word (bits x.2.2.val)) := counts.snd
  let lhs := (Tickets.below b).prod (momentTickets.pull Prod.fst pair.fst)
  let rhs := (Tickets.below a).prod (massTickets.pull Prod.fst pair.fst)
  exact lhs.compare rhs r bad

theorem genusTest_eq : Recognized (genusTest Eq) :=
  existential Eq index_eq

theorem genusTest_le : Recognized (genusTest (· ≤ ·)) :=
  existential _ ((lt_time threshold index_bits).neg.congr fun _ => by omega)

theorem genusTest_ge : Recognized (genusTest (· ≥ ·)) :=
  existential _ ((lt_time index_bits threshold).neg.congr fun _ => by omega)

/-- The arithmetic criterion for a genus level is an existential
statement about physical permutation solutions. -/
theorem coeff_pos_iff (t : Target) (j : Nat) :
    0 < coeff t j ↔ ∃ x : Fibre t, genus t.table x.val = j := by
  rw [size_pos (coeff_size t j)]
  exact ⟨fun ⟨x⟩ => ⟨x.val,x.property⟩,fun ⟨x,h⟩ => ⟨⟨x,h⟩⟩⟩

theorem genusTest_solution (r : Relation) (t : Target) (j : Nat) :
    genusTest r (indexed t j) ↔ ∃ x : Fibre t, r (genus t.table x.val) j := by
  rw [genusTest_on]
  constructor
  · rintro ⟨i,h,positive⟩
    obtain ⟨x,rfl⟩ := (coeff_pos_iff t i).mp positive
    exact ⟨x,h⟩
  · rintro ⟨x,h⟩
    exact ⟨_,h,(coeff_pos_iff t _).mpr ⟨x,rfl⟩⟩

theorem mass_member : SharpP (Code.table.total 0 fun t => mass (coeff t) t.degree) :=
  massTickets.encoded false

theorem moment_member : SharpP (Code.table.total 0 fun t => moment (coeff t) t.degree) :=
  momentTickets.encoded false

theorem meanTest_zero_denominator (r : Relation) (t : Target) (a : Nat) :
    ¬ meanTest r (ratio t a 0) := by
  rintro ⟨⟨u,c,b⟩,eq,_⟩
  change frame (printed u) (frame (bits c) (bits b.val)) =
    frame (printed t) (frame (bits a) (bits 0)) at eq
  have zero := bits_inj (frame_inj (frame_inj eq).2).2
  exact Nat.ne_of_gt b.property zero

/-- On an empty fibre these languages compare two zero totals. No
conditional expectation is assigned to the empty fibre. -/
theorem meanTest_empty (r : Relation) (t : Target) (a b : Nat)
    (hb : 0 < b) (empty : ∀ _ : Fibre t, False) :
    meanTest r (ratio t a b) ↔ r 0 0 := by
  have zero (w : Nat → Nat) : tally t w = 0 := by
    apply Classical.byContradiction
    intro h
    obtain ⟨j,_,hj⟩ := (tally_pos t w).mp (Nat.pos_of_ne_zero h)
    obtain ⟨x,_⟩ := (coeff_pos_iff t j).mp hj
    exact empty x
  rw [meanTest_on _ _ _ _ hb,← moment_tally,← mass_tally,zero,zero,Nat.mul_zero,Nat.mul_zero]

#print axioms genusTest_solution
#print axioms mass_member
#print axioms moment_member
#print axioms meanTest_zero_denominator
#print axioms meanTest_empty
#print axioms coefficient_member
#print axioms value_member
#print axioms signed_member
#print axioms signTest_member
#print axioms meanTest_member
#print axioms genusTest_eq
#print axioms genusTest_le
#print axioms genusTest_ge
end Count.Profile
