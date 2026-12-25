import CompareAudit

/-! A language on all words. The degree test compares the decoded row counts. -/
namespace Count.Compare.Degree
open TreeTime TapeBridge Reduction DefinitionAudit

def problem (r : Relation) (w : Bits) : Prop :=
  ∃ a b : Target, a.degree = b.degree ∧ pairOf a b = w ∧ r (fibre a) (fibre b)

def EqualFibres : Language := problem Eq
def MoreSolutions : Language := problem (· > ·)

def aligned (w : Bits) : Bool :=
  decide ((Binary.decode (splitWord w).1).length = (Binary.decode (splitWord w).2).length)

theorem aligned_time : P word (fun w => D.bit (aligned w)) := by
  have n := length_time.pull Binary.decode Binary.decode_time
  have x := n.pull (fun w => (splitWord w).1) split_time.fst
  have y := n.pull (fun w => (splitWord w).2) split_time.snd
  refine (x.eq y).cast ?_
  intro w
  unfold aligned
  simp only [D.num_inj.eq_iff]

theorem aligned_pair (a b : Target) :
    aligned (pairOf a b) = true ↔ a.degree = b.degree := by
  rw [aligned,pairOf,split_frame,decide_eq_true_eq,decoded_degree,decoded_degree]

theorem spec (r : Relation) (w : Bits) :
    problem r w ↔ aligned w = true ∧ Compare.problem r w := by
  constructor
  · rintro ⟨a,b,eq,rfl,h⟩
    exact ⟨(aligned_pair a b).mpr eq,a,b,rfl,h⟩
  · rintro ⟨eq,a,b,rfl,h⟩
    exact ⟨a,b,(aligned_pair a b).mp eq,rfl,h⟩

theorem on_pair (r : Relation) (a b : Target) :
    problem r (pairOf a b) ↔ a.degree = b.degree ∧
      r (multiplicity (printed a)) (multiplicity (printed b)) := by
  rw [spec,aligned_pair,Compare.on_pair]

theorem mismatch (r : Relation) {a b : Target} (ne : a.degree ≠ b.degree) :
    ¬ problem r (pairOf a b) := fun h => ne ((on_pair r a b).mp h).1

theorem reject {w : Bits} (no : valid w ≠ true) (r : Relation) : ¬ problem r w :=
  fun h => Compare.reject no r ((spec r w).mp h).2

private theorem pull_count {f : FunctionOnWords} (h : SharpP f)
    (u : Bits → Bits) (p : P word (fun w => word (u w))) :
    SharpP (fun w => f (u w)) := by
  obtain ⟨a,gen,count⟩ := h.network
  exact NetworkCount.sharp ⟨fun w => a (u w),gen.pull u p,fun w => count (u w)⟩

/-- Send a degree mismatch to a word rejected by the unrestricted test.
Ordinary validity, including canonical encoding, is still checked. -/
theorem problem_counts (r : Relation) (bad : ¬ r 0 1) : ByCounts r (problem r) := by
  let gate (w : Bits) := if aligned w then w else []
  have p : P word (fun w => word (gate w)) :=
    (aligned_time.cond (P.arg word) (P.const word (word []))).cast
      (fun w => by unfold gate; split <;> rfl)
  obtain ⟨f,g,hf,hg,ok⟩ := Compare.problem_counts r bad
  refine ⟨_,_,pull_count hf gate p,pull_count hg gate p,fun w => ?_⟩
  rw [← ok,spec]
  by_cases eq : aligned w = true
  · simp only [gate,eq,↓reduceIte,true_and]
  · have no := Compare.reject (w := []) (by decide) r
    simp only [gate,ite_eq_right eq,eq,no,Bool.false_eq_true,false_and]

private theorem decoded_rows {n : Nat} (c : Fin n → Fin n) :
    (Binary.decode (Binary.encode (rows c))).length = n := by
  rw [Binary.decode_encode,rows,List.length_ofFn]
  intro i hi
  rw [rows,List.length_ofFn]
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  exact (c j).isLt

/-- On ordinary bijections this checks the shared degree and counts
permutations satisfying the equation with the predecessor cycle. -/
theorem on_tables (r : Relation) {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (c : Fin n → Fin n) (d : Fin m → Fin m) (bc : Bij c) (bd : Bij d) :
    problem r (frame (Binary.encode (rows c)) (Binary.encode (rows d))) ↔
      n = m ∧ r (card (Audit.Solutions hn c)) (card (Audit.Solutions hm d)) := by
  rw [spec,Compare.on_tables r hn hm c d bc bd,aligned,split_frame,decide_eq_true_eq,
    decoded_rows,decoded_rows]

#print axioms aligned_time
#print axioms on_pair
#print axioms mismatch
#print axioms reject
#print axioms problem_counts
#print axioms on_tables
end Count.Compare.Degree
