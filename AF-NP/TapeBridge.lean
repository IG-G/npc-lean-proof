import BitReduction

/-!
The one-tape question separates into two simulation statements.
TapeCompleteness proves both and applies the implications below.
TapeTotal also proves termination on every branch.
-/
namespace TreeTime.TapeBridge
abbrev Bits := List Bool

/-- Keep or drop each name in order. Only one choice per item is read. -/
def select : List D → (Nat → Bool) → List D
  | [], _ => []
  | i :: l, z =>
    let tail := select l (fun t => z (t+1))
    if z 0 then i :: tail else tail

theorem select_prefix (l : List D) (a b : Nat → Bool)
    (h : ∀ i, i < l.length → a i = b i) : select l a = select l b := by
  induction l generalizing a b with
  | nil => rfl
  | cons i l ih =>
    have eq := ih (fun t => a (t+1)) (fun t => b (t+1))
      (fun t ht => h (t+1) (by simp [ht]))
    simp only [select, eq, h 0 (by simp)]

theorem select_size (l : List D) (z : Nat → Bool) :
    (D.list (select l z)).size ≤ (D.list l).size := by
  induction l generalizing z with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have le := ih (fun t => z (t+1))
    cases h : z 0 <;> simp only [select,h,Bool.false_eq_true,↓reduceIte,D.list,D.size] <;> omega

theorem select_filter {A : Type} (l : List A) (key : A → D) (s : A → Bool) :
    ∃ z, select (l.map key) z = (l.filter s).map key := by
  induction l with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons i l ih =>
    obtain ⟨z,h⟩ := ih
    let a : Nat → Bool := fun n => match n with
      | 0 => s i
      | t+1 => z t
    refine ⟨a,?_⟩
    cases t : s i <;> simp [select,a,t,h]

def certificate (g : Prog) (w : Bits) (z : Nat → Bool) : D :=
  D.list (select (g.eval (word w)).items z)

def passes (g v : Prog) (w : Bits) (z : Nat → Bool) : Prop :=
  v.eval (.pair (word w) (certificate g w z)) = D.bit true

/-- A fixed generator and test suffice for all lengths. -/
theorem selection_form {L : Bits → Prop} (np : NP word L) :
    ∃ g v : Prog, ∀ w, L w ↔ ∃ z, passes g v w z := by
  obtain ⟨a,uniform,hL⟩ := np
  let src (s : Bits × D) := D.pair (word s.1) s.2
  obtain ⟨v,hv⟩ := Net.verify (fun s : Bits × D => a s.1) Prod.snd
    (uniform.pull Prod.fst (P.arg src).fst) (P.arg src).snd
  obtain ⟨g,hg⟩ := uniform
  have check (w : Bits) (c : D) :
      v.eval (.pair (word w) c) = D.bit ((a w).check c) := hv (w,c)
  refine ⟨.fst g,v,fun w => ?_⟩
  constructor
  · intro yes
    obtain ⟨s,hs⟩ := (hL w).mp yes
    obtain ⟨z,hz⟩ := select_filter (a w).wires.xs (a w).wkey s
    have eq : certificate (.fst g) w z = (a w).certificate s := by
      simp only [certificate,Prog.eval,hg,Net.code,D.fst,Key.pack,D.items_list,Net.certificate]
      exact congrArg D.list hz
    refine ⟨z,?_⟩
    unfold passes
    rw [eq,check,((a w).check_iff _).mpr (by rw [Net.readBack]; exact hs)]
  · rintro ⟨z,ok⟩
    unfold passes at ok
    rw [check] at ok
    exact (hL w).mpr ⟨_,((a w).check_iff _).mp (Key.bits.inj ok)⟩

/-- The bound includes both programs, all available choices and the
selected tree. It holds for every branch, including rejecting ones. -/
theorem selection_bound (g v : Prog) :
    ∃ b : Poly, ∀ w z,
      g.cost (word w) + (g.eval (word w)).items.length + (certificate g w z).size +
      v.cost (.pair (word w) (certificate g w z)) ≤ b.val w.length := by
  let out := linear.subst g.bound
  let arg := linear + out + Poly.lit 1
  refine ⟨out + out + arg.subst v.bound,?_⟩
  intro w z
  have first : g.cost (word w) + (g.eval (word w)).size ≤ out.val w.length := by
    rw [show out = linear.subst g.bound from rfl,Poly.val_subst]
    exact Nat.le_trans (g.cost_bound _) (g.bound.mono (word_le w))
  have small : (certificate g w z).size ≤ (g.eval (word w)).size := by
    simpa only [certificate,D.list_items] using select_size (g.eval (word w)).items z
  have le : (D.pair (word w) (certificate g w z)).size ≤ arg.val w.length := by
    have := word_le w
    simp only [arg,D.size,Poly.val]
    omega
  have second := Nat.le_trans (v.cost_bound _) (v.bound.mono le)
  have := (g.eval (word w)).items_length
  rw [Poly.val_add,Poly.val_add,Poly.val_subst arg v.bound]
  omega

/-- Filter a serialized list without decoding its keys. Fuel is bounded by the
length of the generator output. The cost charges the prefix scan, the choice,
copying the key and the constructor of a retained item. -/
def scan : Nat → Bits → (Nat → Bool) → Bits × Nat
  | fuel+1, true :: stream, z =>
    let h := Prefix.split stream
    let r := scan fuel h.1.2 (fun t => z (t+1))
    (if z 0 then BitRun.pair h.1.1 r.1 else r.1, h.2 + h.1.1.length + r.2 + 4)
  | _, _, _ => ([false],1)

theorem scan_correct (l : List D) (z : Nat → Bool) (fuel : Nat) (le : l.length ≤ fuel) :
    let r := scan fuel (D.list l).bits z
    r.1 = (D.list (select l z)).bits ∧ r.2 ≤ 7 * (D.list l).size := by
  induction l generalizing z fuel with
  | nil => cases fuel <;> exact ⟨rfl,by change 1 ≤ 7 * 1; decide⟩
  | cons i l ih =>
    cases fuel with
    | zero => simp at le
    | succ k =>
      obtain ⟨ok,cost⟩ := ih (fun t => z (t+1)) k (Nat.le_of_succ_le_succ le)
      simp only [D.list,D.bits,scan,Prefix.split_bits,Prefix.split_exact,D.bits_length,D.size]
      refine ⟨?_,by omega⟩
      cases h : z 0 <;> simp [select,h,ok,BitRun.pair,D.bits]

/-- One complete branch on raw input bits. Choice bits are consumed
only while scanning the output of the first program. -/
def branch (g v : Prog) (w : Bits) (z : Nat → Bool) : Bool × Nat :=
  let x := packWord w
  let y := BitRun.run g x
  let c := scan y.1.length y.1 z
  let s := BitRun.run v (BitRun.pair x c.1)
  let r := Prefix.compare [true,false,false] s.1
  (r.1.1,w.length + 2*x.length + y.2 + y.1.length + c.2 + c.1.length + s.2 + r.2 + 5)

theorem branch_correct (g v : Prog) (w : Bits) (z : Nat → Bool) :
    (branch g v w z).1 = true ↔ passes g v w z := by
  have scanOk := (scan_correct _ z _ (g.eval (word w)).items_length).1
  rw [D.list_items] at scanOk
  simp only [branch,packWord_eq,BitRun.value,D.bits_length,scanOk]
  change (Prefix.compare (D.bit true).bits (BitRun.run v
    (D.pair (word w) (certificate g w z)).bits).1).1.1 = true ↔ _
  rw [BitRun.value,Prefix.compare_ok]
  exact ⟨fun h => (D.bits_inj (of_decide_eq_true h)).symm,
    fun h => decide_eq_true (congrArg D.bits (Eq.symm h))⟩

theorem branch_polynomial (g v : Prog) :
    ∃ b : Poly, ∀ w z, (branch g v w z).2 ≤ b.val w.length := by
  obtain ⟨a,ha⟩ := selection_bound g v
  refine ⟨Poly.lit 32*a + Poly.lit 8 * linear.subst g.bound + Poly.lit 9*Poly.X +
    Poly.lit 24,?_⟩
  intro w z
  have first := Nat.le_trans (g.cost_bound (word w)) (g.bound.mono (word_le w))
  have pack := (word_length w).2
  have gWork := BitRun.work g (word w)
  have vWork := BitRun.work v (.pair (word w) (certificate g w z))
  have small := ha w z
  obtain ⟨ok,cost⟩ := scan_correct _ z _ (g.eval (word w)).items_length
  rw [D.list_items] at ok cost
  have short := Prefix.true_cost (BitRun.run v (.pair (word w) (certificate g w z) : D).bits).1
  have eq : BitRun.pair (word w).bits (certificate g w z).bits =
      (D.pair (word w) (certificate g w z)).bits := rfl
  change _ = (certificate g w z).bits at ok
  simp only [branch,packWord_eq,BitRun.value g,D.bits_length,ok,eq,Poly.val,Poly.val_subst]
  omega

theorem stream_form {L : Bits → Prop} (np : NP word L) :
    ∃ (g v : Prog) (b : Poly),
      (∀ w, L w ↔ ∃ z, (branch g v w z).1 = true) ∧
      ∀ w z, (branch g v w z).2 ≤ b.val w.length := by
  obtain ⟨g,v,ok⟩ := selection_form np
  obtain ⟨b,hb⟩ := branch_polynomial g v
  refine ⟨g,v,b,fun w => (ok w).trans ?_,hb⟩
  exact exists_congr fun z => (branch_correct g v w z).symm

/-- Acceptance by a polynomial clock on the one-tape model from Tape. -/
def Recognized (L : Bits → Prop) : Prop :=
  ∃ (S A : Type) (m : TapeMachine S A) (q : Poly), ∀ w,
    L w ↔ m.Accepts w (q.val w.length)

/-- A deterministic one-tape transducer. The halting state is absorbing,
the head returns to zero and the tape contains exactly the output word
in the input alphabet, followed by blanks. -/
def WritesWithin {S A : Type} (m : TapeMachine S A) (f : Bits → Bits)
    (time : Bits → Nat) : Prop :=
  Function.Injective m.input ∧ (∀ b, m.input b ≠ m.blank) ∧
  (∀ s a, m.step s a false = m.step s a true) ∧
  (∀ s a b, m.accept s = true → m.step s a b = ⟨s,a,.stay⟩) ∧
  ∀ w, ∃ t ≤ time w, ∀ z,
    let c := m.run w z t
    m.accept c.state = true ∧ c.head = 0 ∧ c.tape = (m.initial (f w)).tape

def Writes (f : Bits → Bits) : Prop :=
  ∃ (S A : Type) (m : TapeMachine S A) (q : Poly), WritesWithin m f (fun w => q.val w.length)

def Complete (K : Bits → Prop) : Prop :=
  Recognized K ∧ ∀ L, Recognized L → ∃ f, Writes f ∧ ∀ w, L w ↔ K (f w)

/-- Two compiler specifications. Neither mentions the table problem.
The overhead polynomials take the input length plus the charged work.
No accepting run may introduce a false positive, at any time. -/
def SelectionCompiler : Prop :=
  ∀ g v : Prog, ∃ (S A : Type) (m : TapeMachine S A) (q : Poly),
    (∀ w t, m.Accepts w t → ∃ z, (branch g v w z).1 = true) ∧
    ∀ w z, (branch g v w z).1 = true →
      m.Accepts w (q.val (w.length + (branch g v w z).2))

def WordCompiler : Prop :=
  ∀ p : Prog, ∃ (S A : Type) (m : TapeMachine S A) (q : Poly),
    WritesWithin m (fun w => (translate p w).1)
      (fun w => q.val (w.length + (translate p w).2))

theorem of_tape {L : Bits → Prop} (h : Recognized L) : NP word L := by
  obtain ⟨S,A,m,q,ok⟩ := h
  obtain ⟨a,code,eq⟩ := NP_of_machine m q
  exact ⟨a,code,fun w => (ok w).trans (eq w)⟩

theorem recognized_iff (sim : SelectionCompiler) (L : Bits → Prop) :
    Recognized L ↔ NP word L := by
  refine ⟨of_tape,fun h => ?_⟩
  obtain ⟨g,v,b,ok,cost⟩ := stream_form h
  obtain ⟨S,A,m,q,sound,realize⟩ := sim g v
  refine ⟨S,A,m,(Poly.X + b).subst q,fun w => ?_⟩
  constructor
  · intro yes
    obtain ⟨z,hz⟩ := (ok w).mp yes
    obtain ⟨choices,t,le,accept⟩ := realize w z hz
    refine ⟨choices,t,Nat.le_trans le ?_,accept⟩
    rw [Poly.val_subst,Poly.val_add]
    exact q.mono (Nat.add_le_add_left (cost w z) _)
  · exact fun accept => (ok w).mpr (sound w _ accept)

theorem reduction_of_compiler (sim : WordCompiler) {L K : Bits → Prop}
    (h : BitManyOne L K) : ∃ f, Writes f ∧ ∀ w, L w ↔ K (f w) := by
  obtain ⟨p,b,ok⟩ := h
  obtain ⟨S,A,m,q,enc,blank,det,halt,run⟩ := sim p
  refine ⟨fun w => (translate p w).1,
    ⟨S,A,m,(Poly.X + b).subst q,enc,blank,det,halt,?_⟩,fun w => (ok w).1⟩
  intro w
  obtain ⟨t,le,done⟩ := run w
  refine ⟨t,Nat.le_trans le ?_,done⟩
  have work := (ok w).2
  simp only [Poly.val_subst,Poly.val]
  exact q.mono (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) work) _)

theorem complete_of_compilers (test : SelectionCompiler) (write : WordCompiler) :
    Complete Problem := by
  refine ⟨(recognized_iff test Problem).mpr binary_complete.1,?_⟩
  intro L h
  exact reduction_of_compiler write ((np_iff_bit_reduction L).mp (of_tape h))

-- Empty lists, rejected branches and distinct choices for two items.
#guard (scan 1 [false] (fun _ => true)).1 == [false]
#guard (branch .arg (.snd .arg) [false] (fun _ => true)).1
#guard !(branch .arg (.snd .arg) [false] (fun _ => false)).1
#guard (branch .arg (.snd .arg) [true,false] (fun i => decide (i = 1))).1
#guard !(branch .arg (.snd .arg) [true,false] (fun i => decide (i = 0))).1

#print axioms select_prefix
#print axioms select_size
#print axioms select_filter
#print axioms selection_form
#print axioms selection_bound
#print axioms scan_correct
#print axioms branch_correct
#print axioms branch_polynomial
#print axioms stream_form
#print axioms of_tape
#print axioms recognized_iff
#print axioms reduction_of_compiler
#print axioms complete_of_compilers
end TreeTime.TapeBridge
