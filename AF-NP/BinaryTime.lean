import CircuitTime
import TableCheck

/-!
A bit string for an explicit table. Each digit b is encoded by true,b.
Digits occur most significant first. A single false between digit pairs
ends a row. Zero has no digits in the canonical encoding. The parser
also accepts leading zeroes. A missing terminator or digit is an error.

The specification uses ordinary natural numbers. The uniform decoder
saturates the accumulator at the bit length, then compares every entry
with the row count. The empty table represents rejection.
-/
namespace TreeTime.Binary

private def odd (n : Nat) := decide (n % 2 = 1)

private def digits (n : Nat) : List Bool :=
  if n = 0 then [] else digits (n / 2) ++ [true, odd n]
termination_by n
decreasing_by omega

def encode (c : List Nat) : List Bool := c.flatMap (fun n => digits n ++ [false])

private theorem digit_length (n k : Nat) (lt : n < 2 ^ k) : (digits n).length ≤ 2*k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simp at lt; omega
    rw [this,digits]
    simp
  | succ k ih =>
    rw [Nat.pow_succ] at lt
    have := ih (n/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr lt)
    rw [digits]
    split <;> simp <;> omega

theorem encode_bound (c : List Nat) (k : Nat) (small : ∀ i ∈ c, i < 2^k) :
    (encode c).length ≤ c.length * (2*k + 1) := by
  unfold encode
  induction c with
  | nil => simp
  | cons n c ih =>
    have := digit_length n k (small n (by simp))
    have := ih (fun i hi => small i (List.mem_cons_of_mem _ hi))
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil]
    rw [Nat.succ_mul]
    omega

theorem table_bound (c : List Nat) (small : ∀ i ∈ c, i < c.length) :
    (encode c).length ≤ c.length * (2 * c.length.log2 + 3) :=
  encode_bound c (c.length.log2 + 1)
    (fun i hi => Nat.lt_trans (small i hi) Nat.lt_log2_self)

private structure State where
  rows : List Nat
  n : Nat
  dirty : Bool
  pending : Bool

private def clear (r : List Nat) : State := ⟨r,0,false,false⟩

private def step (clip : Nat → Nat) (s : State) (b : Bool) : State :=
  if s.pending then ⟨s.rows,clip (s.n + s.n + b.toNat),true,false⟩
  else if b then ⟨s.rows,s.n,true,true⟩
  else clear (s.n :: s.rows)

private def scan (w : List Bool) := w.foldl (step id) (clear [])

def parse (w : List Bool) : Option (List Nat) :=
  if (scan w).dirty then none else some (scan w).rows.reverse

private theorem read_digits (n : Nat) (r : List Nat) :
    let s := (digits n).foldl (step id) (clear r)
    s.rows = r ∧ s.n = n ∧ s.pending = false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · subst n; exact ⟨rfl,rfl,rfl⟩
    · obtain ⟨rows,num,pending⟩ := ih (n/2) (by omega)
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,step,rows,num,pending,
        Bool.false_eq_true,↓reduceIte,id_eq,odd]
      by_cases h : n%2 = 1 <;> simp [h] <;> omega

private theorem read_rows (c r : List Nat) :
    (encode c).foldl (step id) (clear r) = clear (c.reverse ++ r) := by
  induction c generalizing r with
  | nil => rfl
  | cons n c ih =>
    obtain ⟨rows,num,pending⟩ := read_digits n r
    have this : (digits n ++ [false]).foldl (step id) (clear r) = clear (n :: r) := by
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      unfold step at *
      simp only [pending,num,rows,Bool.false_eq_true,↓reduceIte]
    change ((digits n ++ [false]) ++ encode c).foldl _ _ = _
    rw [List.foldl_append,this,ih,List.reverse_cons,List.append_assoc]
    rfl

theorem parse_encode (c : List Nat) : parse (encode c) = some c := by
  rw [parse,scan,read_rows]
  simp [clear]

private def clipState (m : Nat) (s : State) : State :=
  ⟨s.rows.map (min m),min m s.n,s.dirty,s.pending⟩

private theorem clip_step (m : Nat) (s : State) (b : Bool) :
    step (min m) (clipState m s) b = clipState m (step id s b) := by
  cases s with
  | mk r n d p =>
    cases p <;> cases b <;> simp [step,clear,clipState] <;> omega

private theorem saturated (m : Nat) (w : List Bool) :
    w.foldl (step (min m)) (clear []) = clipState m (scan w) := by
  have aux (l : List Bool) (s : State) :
      l.foldl (step (min m)) (clipState m s) = clipState m (l.foldl (step id) s) := by
    induction l generalizing s with
    | nil => rfl
    | cons b l ih => rw [List.foldl_cons,clip_step,ih,List.foldl_cons]
  simpa only [clipState, clear, List.map_nil, Nat.min_zero, scan] using aux w (clear [])

private theorem rows_bound (w : List Bool) : (scan w).rows.length ≤ w.length := by
  have aux (l : List Bool) (s : State) :
      (l.foldl (step id) s).rows.length ≤ l.length + s.rows.length := by
    induction l generalizing s with
    | nil => simp
    | cons b l ih =>
      rw [List.foldl_cons,List.length_cons]
      have h := ih (step id s b)
      have incr : (step id s b).rows.length ≤ s.rows.length + 1 := by
        unfold step
        split <;> first | exact Nat.le_succ _ | split <;> simp [clear]
      omega
  simpa only [scan,clear,List.length_nil,Nat.add_zero] using aux w (clear [])

private def valid (c : List Nat) := c.all fun n => decide (n < c.length)

private theorem valid_iff (c : List Nat) : valid c = true ↔ ∀ i ∈ c, i < c.length := by
  simp [valid,List.all_eq_true]

private def finish (s : State) : List Nat :=
  if s.dirty then [] else if valid s.rows.reverse then s.rows.reverse else []

def decode (w : List Bool) : List Nat :=
  finish (w.foldl (step (min w.length)) (clear []))

private theorem decode_eq (w : List Bool) : decode w = finish (scan w) := by
  rw [decode,saturated]
  let c := (scan w).rows.reverse
  have le : c.length ≤ w.length := by simpa [c] using rows_bound w
  have ok : valid (c.map (min w.length)) = true ↔ valid c = true := by
    rw [valid_iff,valid_iff,List.length_map]
    constructor
    · intro h i hi
      have := h _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
      omega
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (h j hj)
  simp only [finish,clipState,← List.map_reverse]
  by_cases v : valid c = true
  · have eq : c.map (min w.length) = c := by
      conv => rhs; rw [← List.map_id c]
      exact List.map_congr_left (fun i hi =>
        Nat.min_eq_right (Nat.le_trans (Nat.le_of_lt ((valid_iff c).mp v i hi)) le))
    rw [eq]
  · rw [ite_eq_right (mt ok.mp v),ite_eq_right v]

theorem decode_parse {w : List Bool} {c : List Nat} (eq : parse w = some c)
    (small : ∀ i ∈ c, i < c.length) : decode w = c := by
  rw [decode_eq,finish]
  unfold parse at eq
  split at eq
  · contradiction
  · rename_i h
    obtain rfl := Option.some.inj eq
    simp [h,(valid_iff _).mpr small]

theorem decode_encode (c : List Nat) (small : ∀ i ∈ c, i < c.length) :
    decode (encode c) = c :=
  decode_parse (parse_encode c) small

theorem language (w : List Bool) :
    Reduction.Member (decode w) ↔ ∃ c, parse w = some c ∧ Reduction.Member c := by
  have no : ¬Reduction.Member [] := by
    rintro ⟨n,pos,R,h⟩
    have := congrArg List.length h
    simp at this
    omega
  rw [decode_eq,finish,parse]
  split
  · simp [no]
  · simp only [Option.some.injEq,exists_eq_left']
    split
    · exact Iff.rfl
    · rename_i bad
      refine ⟨fun h => False.elim (no h), fun h => ?_⟩
      obtain ⟨r,b,ok⟩ := (Reduction.member_iff _).mp h
      exact False.elim (bad ((valid_iff _).mpr (Reduction.rows_bounded ok).2.2.2.2))

theorem correct (c : List Nat) : Reduction.Member c ↔ Reduction.Member (decode (encode c)) := by
  simp [language,parse_encode]

variable {X : Type} {e : X → D}

-- A state bound is only needed on prefixes of the scan. The step
-- program itself still works for every state.
private theorem trace {A S : Type} (l : X → List A) (key : A → D) (state : S → D)
    (start : X → S) (next : X → S → A → S) {cap : X → D}
    (h : P e (fun x => D.list ((l x).map key)))
    (init : P e (fun x => state (start x))) (bound : P e cap)
    (limit : ∀ x (pre : List A), pre.length ≤ (l x).length →
      (state (pre.foldl (next x) (start x))).size ≤ (cap x).size)
    (body : ∀ {Y : Type} (r : Y → X) (u : Y → D) (i : Y → A) (s : Y → S),
      P u (fun y => e (r y)) → P u (fun y => key (i y)) → P u (fun y => state (s y)) →
      P u (fun y => state (next (r y) (s y) (i y)))) :
    P e (fun x => state ((l x).foldl (next x) (start x))) := by
  let src (z : X × A × S) := D.pair (e z.1) (.pair (key z.2.1) (state z.2.2))
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := init
  obtain ⟨c,hc⟩ := bound
  obtain ⟨f,hf⟩ := body Prod.fst src (fun z => z.2.1) (fun z => z.2.2)
    (P.arg src).fst (P.arg src).snd.fst (P.arg src).snd.snd
  refine ⟨.fold p q c f,fun x => ?_⟩
  let enc (s : D) (i : A) := D.clip (cap x) (f.eval (.pair (e x) (.pair (key i) s)))
  let acc (pre : List A) := pre.foldl (next x) (start x)
  have aux (ys pre : List A) (le : pre.length + ys.length ≤ (l x).length) :
      ys.foldl enc (state (acc pre)) = state (ys.foldl (next x) (acc pre)) := by
    induction ys generalizing pre with
    | nil => rfl
    | cons i ys ih =>
      have len : (pre ++ [i]).length + ys.length ≤ (l x).length := by
        simp only [List.length_append,List.length_cons,List.length_nil] at le ⊢
        omega
      have agree : acc (pre ++ [i]) = next x (acc pre) i := by
        rw [show acc (pre ++ [i]) = _ from List.foldl_append]; rfl
      have he : enc (state (acc pre)) i = state (acc (pre ++ [i])) := by
        have eq := hf (x,i,acc pre)
        simp only [src] at eq
        unfold enc
        rw [eq,← agree]
        exact D.clip_eq (limit x _ (by omega))
      rw [List.foldl_cons,he,ih _ len,agree,List.foldl_cons]
  simp only [Prog.eval,hp,hq,hc,D.items_list,List.foldl_map]
  exact aux (l x) [] (by simp)

private theorem num_append {a b : X → Nat} (ha : P e (fun x => D.num (a x)))
    (hb : P e (fun x => D.num (b x))) : P e (fun x => D.num (a x + b x)) := by
  unfold D.num at ha hb ⊢
  exact (ha.append hb).cast (fun _ => by rw [List.replicate_append_replicate])

private theorem num_sub {a b : X → Nat} (ha : P e (fun x => D.num (a x)))
    (hb : P e (fun x => D.num (b x))) : P e (fun x => D.num (a x - b x)) := by
  have law (l : List D) (m : Nat) :
      l.foldl (fun n _ => n-1) m = m-l.length := by
    induction l generalizing m with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons,ih,List.length_cons]; omega
  refine (trace (fun x => List.replicate (b x) D.nil) id D.num a
    (fun _ n _ => n-1) ?_ ha ha ?_ ?_).cast ?_
  · simpa only [D.num,List.map_id] using hb
  · intro x l _
    rw [law,D.num_size,D.num_size]
    omega
  · intro Y r u _ j _ _ hj
    exact hj.pred
  · intro x; rw [law,List.length_replicate]

private theorem small {a b : X → Nat} (ha : P e (fun x => D.num (a x)))
    (hb : P e (fun x => D.num (b x))) :
    P e (fun x => D.bit (decide (a x < b x))) :=
  (num_sub ha.succ hb).isZero.cast (fun x =>
    congrArg D.bit (decide_eq_decide.mpr (by omega)))

private theorem min_num {a b : X → Nat} (ha : P e (fun x => D.num (a x)))
    (hb : P e (fun x => D.num (b x))) :
    P e (fun x => D.num (min (a x) (b x))) := by
  refine ((small ha hb).cond ha hb).cast ?_
  intro x
  by_cases lt : a x < b x
  · simp [lt,Nat.min_eq_left (Nat.le_of_lt lt)]
  · simp [lt,Nat.min_eq_right (by omega : b x ≤ a x)]

private def halfCode (n : Nat) := D.pair (D.num (n/2)) (.bit (odd n))

private theorem bit_le (b : Bool) : (D.bit b).size ≤ 3 := by cases b <;> decide

private theorem half {a : X → Nat} (ha : P e (fun x => D.num (a x))) :
    P e (fun x => halfCode (a x)) := by
  have law (l : List D) (m : Nat) :
      l.foldl (fun n _ => n+1) m = m+l.length := by
    induction l generalizing m with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons,ih,List.length_cons]; omega
  refine (trace (fun x => List.replicate (a x) D.nil) id halfCode (fun _ => 0)
    (fun _ n _ => n+1) ?_ (P.const e _) (ha.pair (P.const e (.bit true))) ?_ ?_).cast ?_
  · simpa only [D.num,List.map_id] using ha
  · intro x l le
    rw [law,Nat.zero_add,halfCode]
    have := bit_le (odd l.length)
    simp only [D.size,D.num_size,show (D.bit true).size = 3 by rfl,List.length_replicate] at le ⊢
    omega
  · intro Y r u _ j _ _ hj
    have q : P u (fun y => D.num (j y / 2)) := hj.fst
    have low : P u (fun y => D.bit (odd (j y))) := hj.snd
    refine (low.cond (q.succ.pair (P.const u (.bit false)))
      (q.pair (P.const u (.bit true)))).cast ?_
    intro y
    by_cases h : j y % 2 = 1
    · simp [halfCode,odd,h,show (j y+1)%2 ≠ 1 by omega,show (j y+1)/2 = j y/2+1 by omega]
    · simp [halfCode,odd,h,show (j y+1)%2 = 1 by omega,show (j y+1)/2 = j y/2 by omega]
  · intro x; rw [law,List.length_replicate,Nat.zero_add]

theorem word_bounds (w : List Bool) :
    2 * w.length + 1 ≤ (word w).size ∧ (word w).size ≤ 4 * w.length + 1 := by
  unfold word
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp only [List.map_cons,List.length_cons,D.list,D.size,D.bit] <;> omega

private def emit (s : Nat × List Bool) (_ : D) : Nat × List Bool :=
  if s.1 = 0 then s else (s.1/2, true :: odd s.1 :: s.2)

private def weight (s : Nat × List Bool) := 2*s.1 + s.2.length

private theorem emit_bound (s : Nat × List Bool) (l : List D) :
    weight (l.foldl emit s) ≤ weight s := by
  induction l generalizing s with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [List.foldl_cons]
    refine Nat.le_trans (ih _) ?_
    unfold emit
    split
    · exact Nat.le_refl _
    · simp only [weight,List.length_cons]; omega

private theorem emit_all (n m : Nat) (w : List Bool) (le : n ≤ m) :
    (List.replicate m D.nil).foldl emit (n,w) = (0,digits n ++ w) := by
  induction n using Nat.strongRecOn generalizing m w with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n
      clear le ih
      rw [digits]
      simp only [↓reduceIte,List.nil_append]
      induction m with
      | zero => rfl
      | succ m hm =>
        rw [List.replicate_succ,List.foldl_cons]
        exact hm
    · cases m with
      | zero => omega
      | succ m =>
        rw [List.replicate_succ,List.foldl_cons,digits]
        simp only [emit,zero,↓reduceIte,List.append_assoc,List.cons_append,List.nil_append]
        exact ih (n/2) (by omega) m (true :: odd n :: w) (by omega)

private def emitCode (s : Nat × List Bool) := D.pair (.num s.1) (word s.2)

private theorem bits_time {n : X → Nat} (h : P e (fun x => D.num (n x))) :
    P e (fun x => word (digits (n x))) := by
  have two := num_append h h
  have four := num_append two two
  have got : P e (fun x => emitCode
      ((List.replicate (n x) D.nil).foldl emit (n x,[]))) := by
    refine trace (fun x => List.replicate (n x) D.nil) id emitCode (fun x => (n x,[]))
      (fun _ => emit) ?_ (h.pair (P.const e (word []))) (h.pair four) ?_ ?_
    · simpa only [D.num,List.map_id] using h
    · intro x l _
      have bound := emit_bound (n x,[]) l
      have := (word_bounds (l.foldl emit (n x,[])).2).2
      simp only [weight,List.length_nil,emitCode,D.size,D.num_size] at bound ⊢
      omega
    · intro Y r u i s _ _ hs
      have rem : P u (fun y => D.num (s y).1) := hs.fst
      have next := half rem
      refine (rem.isZero.cond hs (next.fst.pair
        ((P.const u (.bit true)).pair (next.snd.pair hs.snd)))).cast ?_
      intro y
      by_cases zero : (s y).1 = 0 <;> simp only [emit,zero,decide_true,decide_false,
        Bool.false_eq_true,↓reduceIte] <;> rfl
  refine got.snd.cast ?_
  intro x; rw [emit_all _ _ _ (Nat.le_refl _),List.append_nil]; rfl

theorem encode_time : P D.table (fun c => word (encode c)) := by
  unfold word encode
  simp only [List.map_flatMap]
  refine P.flatMap (fun x => x) (fun _ => D.num)
    (fun _ i => (digits i ++ [false]).map D.bit) (P.arg D.table) ?_
  intro Y r u i _ hi
  simp only [List.map_append]
  exact (P.append (a := fun y => (digits (i y)).map D.bit) (b := fun _ => [false].map D.bit)
    (bits_time hi) (P.const u _))

private def stateCode (s : State) :=
  D.pair (D.table s.rows) (.pair (.num s.n) (.pair (.bit s.dirty) (.bit s.pending)))

private def space (n : Nat) :=
  D.pair (D.table (List.replicate n n)) (.pair (.num n) (.pair (.bit true) (.bit true)))

private theorem rows_fit (n k : Nat) (l : List Nat) (le : l.length ≤ k) :
    (D.table (l.map (min n))).size ≤ (D.table (List.replicate k n)).size := by
  induction k generalizing l with
  | zero => simp_all
  | succ k ih =>
    cases l with
    | nil =>
      simp [D.table,Key.pack,List.replicate_succ]
    | cons i l =>
      have := ih l (Nat.le_of_succ_le_succ le)
      simp only [D.table,Key.pack,Key.nats,List.replicate_succ,List.map_cons,
        D.list,D.size,D.num_size] at this ⊢
      omega

private theorem scan_fit (n : Nat) (l : List Bool) (le : l.length ≤ n) :
    (stateCode (l.foldl (step (min n)) (clear []))).size ≤ (space n).size := by
  rw [saturated]
  have fit := rows_fit n n (scan l).rows (Nat.le_trans (rows_bound l) le)
  have := bit_le (scan l).dirty
  have := bit_le (scan l).pending
  simp only [stateCode,clipState,space,D.size,D.num_size,show (D.bit true).size = 3 by rfl]
  omega

private theorem room : P word (fun w => space w.length) := by
  have len := CircuitTime.wordLength
  have many : P word (fun w => D.table (List.replicate w.length w.length)) := by
    refine (P.map (fun x => x) (fun _ => D.bit) (fun w _ => D.num w.length) (P.arg word)
      (fun r _ _ hr _ => len.pull r hr)).cast ?_
    intro w
    simp [D.table,Key.pack,Key.nats,List.map_const']
  exact many.pair (len.pair (P.const word _))

private theorem update {n : X → Nat} {s : X → State} {b : X → Bool}
    (hn : P e (fun x => D.num (n x))) (hs : P e (fun x => stateCode (s x)))
    (hb : P e (fun x => D.bit (b x))) :
    P e (fun x => stateCode (step (min (n x)) (s x) (b x))) := by
  have pend : P e (fun x => D.bit (s x).pending) := hs.snd.snd.snd
  have curr : P e (fun x => D.num (s x).n) := hs.snd.fst
  have bit : P e (fun x => D.num (b x).toNat) :=
    hb.cast (fun x => by cases b x <;> rfl)
  have digit := min_num hn (num_append (num_append curr curr) bit)
  let consume := hs.fst.pair (digit.pair (P.const e (.pair (.bit true) (.bit false))))
  let marker := hs.fst.pair (curr.pair (P.const e (.pair (.bit true) (.bit true))))
  let save := (curr.pair hs.fst).pair (P.const e (.pair (.num 0) (.pair (.bit false) (.bit false))))
  refine (pend.cond consume (hb.cond marker save)).cast ?_
  intro x
  cases h : (s x).pending <;> cases b x <;> simp only [step,h,Bool.false_eq_true,↓reduceIte] <;> rfl

private theorem scanned :
    P word (fun w => stateCode (w.foldl (step (min w.length)) (clear []))) := by
  refine trace (fun x => x) D.bit stateCode (fun _ => clear []) (fun w => step (min w.length))
    (P.arg word) (P.const word _) room (fun w => scan_fit w.length) ?_
  intro Y r u i s he hi hs
  exact update (CircuitTime.wordLength.pull r he) hs hi

private theorem valid_time {c : X → List Nat} (hc : P e (fun x => D.table (c x))) :
    P e (fun x => D.bit (valid (c x))) := by
  have len : P e (fun x => D.num (c x).length) :=
    (P.length (xs := fun x => (c x).map D.num) hc).cast (fun _ => by rw [List.length_map])
  have tests := P.map c (fun _ => D.num) (fun x i => .bit (decide (i < (c x).length))) hc
    (fun r _ _ he hi => small hi (len.pull r he))
  have ok := P.map c (fun _ => D.num) (fun _ _ => .bit true) hc
    (fun _ u _ _ _ => P.const u _)
  refine (tests.eq ok).cast ?_
  intro x
  let l := c x
  have agree : D.list (l.map (fun i => D.bit (decide (i < l.length)))) =
      D.list (l.map (fun _ => D.bit true)) ↔ valid l = true := by
    rw [valid_iff]
    constructor
    · intro same i hi
      have eq := congrArg D.items same
      rw [D.items_list,D.items_list,List.map_inj_left] at eq
      exact of_decide_eq_true (Key.bits.inj (eq i hi))
    · intro h
      exact congrArg D.list (List.map_congr_left (fun i hi =>
        congrArg D.bit (decide_eq_true (h i hi))))
  exact congrArg D.bit (Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact agree))

theorem decode_time : P word (fun w => D.table (decode w)) := by
  let s (w : List Bool) := w.foldl (step (min w.length)) (clear [])
  have dirty : P word (fun w => D.bit (s w).dirty) := scanned.snd.snd.fst
  have rows : P word (fun w => D.table (s w).rows.reverse) := by
    refine (P.reverse (xs := fun w => (s w).rows.map D.num) scanned.fst).cast ?_
    intro w
    rw [← List.map_reverse]
    rfl
  have v := valid_time rows
  let no := P.const word (D.table [])
  refine (dirty.cond no (v.cond rows no)).cast ?_
  intro w
  change _ = D.table (finish (s w))
  unfold finish
  split <;> first | rfl | split <;> rfl

-- Canonical order, leading zeroes, malformed suffixes and an oversized integer.
#guard encode [0,1,2] == [false,true,true,false,true,true,true,false,false]
#guard parse [false,true] == none
#guard parse [false,true,false] == none
#guard decode [true,false,false] == [0]
#guard decode [true,true,false] == []
#guard decode (List.replicate 64 true ++ [false]) == []
#guard decode (encode [2,0,1]) == [2,0,1]
#guard parse (encode [99,999]) == some [99,999]

#print axioms decode_parse
#print axioms decode_encode
#print axioms table_bound
#print axioms word_bounds
#print axioms parse_encode
#print axioms language
#print axioms correct
#print axioms encode_time
#print axioms decode_time

end TreeTime.Binary
