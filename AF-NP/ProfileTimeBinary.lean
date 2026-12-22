import ProfileTimeCycles

/-! Generating the dense binary input network, including its variable wire names. -/
namespace Count.Profile.Digits
open TreeTime CircuitSAT Unary
open GraphSAT (Pos)
variable {X : Type} {e : X → TreeTime.D}

def State.code (t : State) := D.pair t.s.net.code
  (.pair (t.s.net.wkey t.s.root) (.pair (t.s.net.wkey t.positive)
    (t.s.net.wkey.pack t.s.marks)))

private theorem moved (v : X → Net) (g : ∀ x, Gate (v x).V)
    (h : P e (fun x => gateCode (v x).wkey (g x))) :
    P e (fun x => gateCode ((v x).wkey.sum Key.pos) (move (g x))) := by
  let a := h.snd.fst.tagged false
  let b := h.snd.snd.fst.tagged false
  let c := h.snd.snd.snd.tagged false
  refine ((h.fst.eq (P.const e (.bit true))).cond
    ((a.pair (b.pair c)).tagged true) ((a.pair h.snd.snd).tagged false)).cast ?_
  intro x; cases g x <;> rfl

private theorem fixedRows (t : X → State) (b : Bool) (h : P e (fun x => (t x).code)) :
    P e (fun x => D.list (GraphSlots.points.xs.map (fun i =>
      D.pair ((step (t x) b).s.net.gkey (.inr i)) ((step (t x) b).s.net.row (.inr i))))) := by
  let w (i : Pos) := P.const e (D.pair (.bit true) (Key.pos i))
  let point (i : FourPositions.Point) := P.const e (D.pair (.bit true) (Key.point i))
  let pin := ((w .right).pair (P.const e (.bit true))).tagged false
  let r := h.snd.fst.tagged false
  let q := h.snd.snd.fst.tagged false
  let last := ((point .D).pair pin).pair (P.const e .nil)
  cases b
  · exact ((point .A).pair ((r.pair (r.pair (w .mid))).tagged true)).pair
      (((point .B).pair ((r.pair ((w .left).pair (w .mid))).tagged true)).pair
        (((point .C).pair pin).pair last))
  · exact ((point .A).pair (((w .left).pair ((w .left).pair (w .mid))).tagged true)).pair
      (((point .B).pair (((w .left).pair (r.pair (w .mid))).tagged true)).pair
        (((point .C).pair (((w .left).pair (q.pair (w .right))).tagged true)).pair last))

private theorem step_time (t : X → State) (b : Bool) (h : P e (fun x => (t x).code)) :
    P e (fun x => (step (t x) b).code) := by
  let v (x) := (t x).s.net
  have wires := P.combine (fun x => (v x).wkey) (fun _ => Key.pos) (fun x => (v x).wires)
    (fun _ => GraphSAT.positions) h.fst.fst (P.const e (Key.pos.pack GraphSAT.positions.xs))
  have gates : P e (fun x =>
      (step (t x) b).s.net.gkey.tab (step (t x) b).s.net.gates.xs (step (t x) b).s.net.row) := by
    refine P.blocks (fun x => (v x).gates) (fun _ => GraphSlots.points)
      (fun x i => D.pair ((step (t x) b).s.net.gkey i) ((step (t x) b).s.net.row i))
      ?_ (fixedRows t b h)
    apply P.map (fun x => (v x).gates.xs)
      (fun x i => D.pair ((v x).gkey i) ((v x).row i)) _ h.fst.snd
    intro Y r u i _ hi
    exact (hi.fst.tagged false).pair
      (moved (v ∘ r) (fun y => (v (r y)).network.gate (i y)) hi.snd)
  have marks : P e (fun x => (step (t x) b).s.net.wkey.pack (step (t x) b).s.marks) := by
    unfold Key.pack
    simp only [step,List.map_map]
    exact P.map (fun x => (t x).s.marks) (fun x => (v x).wkey.code)
      (fun x i => D.pair (.bit false) ((v x).wkey i)) h.snd.snd.snd
      (fun _ _ _ _ hi => hi.tagged false)
  have hr : P e (fun x => (step (t x) b).s.net.wkey (step (t x) b).s.root) := by
    cases b
    · exact P.const e (.pair (.bit true) (Key.pos .left))
    · exact h.snd.fst.tagged false
  exact (wires.pair gates).pair (hr.pair ((h.snd.snd.fst.tagged false).pair marks))

private theorem finish_time (t : X → State) (h : P e (fun x => (t x).code)) :
    P e (fun x => (finish (t x).s).code) := by
  let v (x) := (t x).s.net
  have old := P.map (fun x => (v x).gates.xs)
    (fun x i => D.pair ((v x).gkey i) ((v x).row i))
    (fun x i => D.pair (.pair (.bit false) ((v x).gkey i)) ((v x).row i)) h.fst.snd
    (fun _ _ _ _ hi => (hi.fst.tagged false).pair hi.snd)
  have pin := ((P.const e (.pair (.bit true) .nil)).pair
    ((h.snd.fst.pair (P.const e (.bit true))).tagged false)).pair (P.const e .nil)
  refine h.fst.fst.pair ?_
  refine P.blocks (fun x => (v x).gates) (fun _ => (⟨[()],by simp,by intro i; simp⟩ : Lift.Cover Unit))
    (fun x i => D.pair ((finish (t x).s).gkey i) ((finish (t x).s).row i)) old pin

-- The number of rows and the length of every key grow only linearly.
private structure Fits (t : State) (n : Nat) : Prop where
  wires : t.s.net.wires.xs.length ≤ n
  gates : t.s.net.gates.xs.length ≤ n
  marks : t.s.marks.length ≤ n
  wire : ∀ i, (t.s.net.wkey i).size ≤ n
  gate : ∀ i, (t.s.net.gkey i).size ≤ n

private theorem next_fit {t : State} {n : Nat} (h : Fits t n) (b : Bool) :
    Fits (step t b) (n+12) := by
  constructor
  · have := h.wires
    simp only [step,GraphSAT.combine,List.length_append,List.length_map]
    rw [show GraphSAT.positions.xs.length = 3 by rfl]; omega
  · have := h.gates
    simp only [step,GraphSAT.combine,List.length_append,List.length_map]
    rw [show GraphSlots.points.xs.length = 4 by rfl]; omega
  · simpa only [step,List.length_map] using Nat.le_trans h.marks (Nat.le_add_right n 12)
  · rintro (i | j)
    · have := h.wire i
      change (D.pair (.bit false) (t.s.net.wkey i)).size ≤ _
      rw [D.size,show (D.bit false).size = 1 by rfl]; omega
    · have q : ∀ j, (D.pair (.bit true) (Key.pos j)).size ≤ 12 := by
        intro j; cases j <;> decide
      exact Nat.le_trans (q j) (Nat.le_add_left _ _)
  · rintro (i | j)
    · have := h.gate i
      change (D.pair (.bit false) (t.s.net.gkey i)).size ≤ _
      rw [D.size,show (D.bit false).size = 1 by rfl]; omega
    · have q : ∀ j, (D.pair (.bit true) (Key.point j)).size ≤ 12 := by
        intro j; cases j <;> decide
      exact Nat.le_trans (q j) (Nat.le_add_left _ _)

private theorem list_fit {A : Type} (k : A → TreeTime.D) (l : List A) {m n : Nat}
    (hk : ∀ i, (k i).size ≤ m) (hl : l.length ≤ n) :
    (D.list (l.map k)).size ≤ n*(m+1)+1 := by
  apply Nat.le_trans (m := l.length*(m+1)+1) _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ hl) _)
  clear hl
  induction l with
  | nil => simp [D.size]
  | cons i l ih =>
    rw [List.map_cons,D.list,D.size,List.length_cons,Nat.succ_mul]
    have := hk i
    omega

private def limit (n : Nat) := (n+1)*(5*n+20)

private theorem code_fit {t : State} {n : Nat} (h : Fits t n) :
    t.code.size ≤ (D.num (limit n)).size := by
  have wr := list_fit _ _ h.wire h.wires
  have mk := list_fit _ _ h.wire h.marks
  have gr : ∀ i, (D.pair (t.s.net.gkey i) (t.s.net.row i)).size ≤ 4*n+10 := by
    intro i
    rw [D.size,Net.row]
    have := h.gate i
    cases t.s.net.network.gate i with
    | nand x y z =>
      have := h.wire x
      have := h.wire y
      have := h.wire z
      simp only [gateCode,D.size,show (D.bit true).size = 3 by rfl]; omega
    | pin i b =>
      have := h.wire i
      have : (D.bit b).size ≤ 3 := by cases b <;> decide
      simp only [gateCode,D.size,show (D.bit false).size = 1 by rfl]; omega
  have gt := list_fit _ _ gr h.gates
  have := h.wire t.positive
  have := h.wire t.s.root
  simp only [State.code,Net.code,Key.pack,Key.tab,D.size,D.num_size,limit,Nat.add_mul,
    Nat.mul_add,Nat.mul_one,Nat.one_mul,← Nat.mul_left_comm 4 n,
    ← Nat.mul_left_comm 5 n] at *
  omega

private def act (t : State) : Option Bool → State
  | none => raise t
  | some b => step t b

private def key : Option Bool → TreeTime.D
  | none => .nil
  | some b => .pair (.bit b) .nil

private theorem act_time (t : X → State) (i : X → Option Bool)
    (ht : P e (fun x => (t x).code)) (hi : P e (fun x => key (i x))) :
    P e (fun x => (act (t x) (i x)).code) := by
  have up : P e (fun x => (raise (t x)).code) :=
    ht.fst.pair (ht.snd.fst.pair (ht.snd.fst.pair (ht.snd.fst.pair ht.snd.snd.snd)))
  refine ((hi.eq (P.const e .nil)).cond up ((hi.fst.eq (P.const e (.bit true))).cond
    (step_time t true ht) (step_time t false ht))).cast ?_
  intro x; rcases i x with _ | (_ | _) <;> rfl

private theorem fit_trace (l : List (Option Bool)) :
    Fits (l.foldl act start) (1+l.length*12) := by
  rw [← List.reverse_reverse l]
  generalize l.reverse = v
  induction v with
  | nil => exact ⟨by decide,by decide,by decide,fun _ => Nat.le_refl _,fun _ => Nat.le_refl _⟩
  | cons i l ih =>
    rw [List.reverse_cons]
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
      List.length_singleton,Nat.succ_mul,← Nat.add_assoc]
    cases i with
    | some b => exact next_fit ih b
    | none =>
      refine ⟨Nat.le_trans ih.wires (Nat.le_add_right _ _),
        Nat.le_trans ih.gates (Nat.le_add_right _ _),?_,
        fun i => Nat.le_trans (ih.wire i) (Nat.le_add_right _ _),
        fun i => Nat.le_trans (ih.gate i) (Nat.le_add_right _ _)⟩
      change (l.reverse.foldl act start).s.marks.length + 1 ≤ _
      have := ih.marks
      omega

private def events (b : Bool) : List (Option Bool) :=
  if b then [some true,some false] else [some true]

private def run (n : Nat) := none :: (bits n).reverse.flatMap events
private def program (Q : List Nat) := Q.reverse.flatMap run

private theorem run_eq (t : State) (n : Nat) :
    (run n).foldl act t = writeNat (raise t) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n = 0
    · subst n; rw [writeNat]; simp [run,act]
    · have h := ih (n/2) (by omega)
      simp only [run,List.foldl_cons] at h
      rw [writeNat,dite_eq_right z,run,bits,ite_eq_right z,List.reverse_cons,List.flatMap_append,
        List.foldl_cons,List.foldl_append,h,List.flatMap_singleton]
      by_cases q : n % 2 = 0
      · rw [ite_eq_left q]; have eq : decide (n%2 = 1) = false := by simp [q]
        change (events (decide (n%2 = 1))).foldl _ _ = _
        rw [eq]; rfl
      · rw [ite_eq_right q]; have eq : decide (n%2 = 1) = true := decide_eq_true (by omega)
        change (events (decide (n%2 = 1))).foldl _ _ = _
        rw [eq]; rfl

private theorem program_eq (Q : List Nat) : (program Q).foldl act start = build Q := by
  induction Q with
  | nil => rfl
  | cons n Q ih =>
    simp only [program,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      List.foldl_append,run_eq,build] at *
    rw [ih]

def denseCode (Q : List Nat) := D.list (Q.map (fun n => word (bits n)))

private theorem program_time :
    P denseCode (fun Q => D.list ((program Q).map key)) := by
  have src : P denseCode (fun Q => D.list (Q.map (fun n => word (bits n)))) := P.arg _
  simp only [program,List.map_flatMap]
  apply P.flatMap List.reverse (fun _ n => word (bits n))
    (fun _ n => (run n).map key) (src.reverse.cast (fun Q => by rw [List.map_reverse]))
  intro Y r u i _ hi
  have hh : P u (fun y => D.list ((bits (i y)).map D.bit)) := hi
  simp only [run,List.map_cons,List.map_flatMap,D.list]
  apply (P.const u .nil).pair
  apply P.flatMap (fun y => (bits (i y)).reverse) (fun _ => D.bit)
    (fun _ b => (events b).map key) (hh.reverse.cast (fun y => by rw [List.map_reverse]))
  intro Z _ w b _ hb
  exact (hb.cond (P.const w (.list ((events true).map key)))
    (P.const w (.list ((events false).map key)))).cast (fun z => by cases b z <;> rfl)

private theorem built : P denseCode (fun Q => (build Q).code) := by
  have len : P denseCode (fun Q => D.num (program Q).length) :=
    program_time.length.cast (fun _ => by rw [List.length_map])
  let n (Q) := 1+(program Q).length*12
  have hn : P denseCode (fun Q => D.num (n Q)) :=
    plus (a := fun _ => 1) (P.const _ _) (times len (b := fun _ => 12) (P.const _ _))
  have cap : P denseCode (fun Q => D.num (limit (n Q))) :=
    times hn.succ (plus (times (a := fun _ => 5) (P.const _ _) hn)
      (b := fun _ => 20) (P.const _ _))
  let acc (l : List (Option Bool)) := l.foldl act start
  let more (l : List (Option Bool)) (i : Option Bool) := l ++ [i]
  have law (l : List (Option Bool)) : l.foldl more [] = l := by
    suffices ∀ a, l.foldl more a = a ++ l by rw [this [],List.nil_append]
    induction l with
    | nil => exact fun a => (List.append_nil a).symm
    | cons i l ih => intro a; simp [ih,more]
  refine (Binary.trace program key (fun l => (acc l).code) (fun _ => []) (fun _ => more)
    program_time (P.const denseCode start.code) cap ?_ ?_).cast ?_
  · intro Q l le
    rw [law]
    have hl := code_fit (fit_trace l)
    refine Nat.le_trans hl ?_
    have lt : 1+l.length*12 ≤ n Q := by unfold n; omega
    rw [D.num_size,D.num_size]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.add_le_add_right lt 1)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 5 lt) 20))) 1
  · intro Y _ _ i s _ hi hs
    exact (act_time (acc ∘ s) i hs hi).cast (fun y => by
      simp only [Function.comp_apply,acc,more,List.foldl_append,List.foldl_cons,List.foldl_nil])
  · intro Q; rw [law]; unfold acc; rw [program_eq]

theorem network_time : P denseCode (fun Q => (binaryNet Q).code) := finish_time build built
theorem marks_time :
    P denseCode (fun Q => (binaryNet Q).wkey.pack (binaryMarks Q)) := built.snd.snd.snd

#print axioms network_time
#print axioms marks_time
end Count.Profile.Digits
