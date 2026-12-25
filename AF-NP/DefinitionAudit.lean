import TapeTotal

/-!
A separate statement check for TapeTotal. Keep only the local machine
semantics and the bit format. Use finite choice strings, a single final
observation time and ordinary bijections with modular arithmetic.
-/
namespace TreeTime.DefinitionAudit
open TapeBridge

variable {S A : Type} {n : Nat}

def Bij (f : Fin n → Fin n) : Prop :=
  Function.Injective f ∧ Function.Surjective f

def predMod (h : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ h⟩

def rows (c : Fin n → Fin n) := List.ofFn (fun i => (c i).val)

def Reachable (h : 0 < n) (c : Fin n → Fin n) : Prop :=
  ∃ r : Fin n → Fin n, Bij r ∧ ∀ i, c i = r (r (predMod h (r i)))

def Language (w : List Bool) : Prop :=
  ∃ (n : Nat) (h : 0 < n) (c : Fin n → Fin n),
    Bij c ∧ Binary.parse w = some (rows c) ∧ Reachable h c

private theorem bij (p : Lift.Perm (Fin n)) : Bij p.f :=
  ⟨p.inj, fun y => ⟨p.g y,p.right y⟩⟩

private noncomputable def pack (c : Fin n → Fin n) (b : Bij c) : Lift.Perm (Fin n) :=
  ⟨c,fun i => Classical.choose (b.2 i),
    fun i => b.1 (Classical.choose_spec (b.2 (c i))),
    fun i => Classical.choose_spec (b.2 i)⟩

private theorem phys (h : 0 < n) : @Lift.physical n = predMod h :=
  funext fun i => Fin.ext (Lift.physical_val i)

theorem equation (h : 0 < n) (p : Lift.Perm (Fin n)) :
    Reduction.Reached p ↔ Reachable h p.f := by
  unfold Reduction.Reached Reachable
  rw [phys h]
  constructor
  · rintro ⟨r,e⟩
    exact ⟨r.f,bij r,e⟩
  · rintro ⟨r,b,e⟩
    exact ⟨pack r b,e⟩

private def cycle (n : Nat) : Lift.Perm (Fin n) where
  f := Lift.physical
  g i := ⟨if i.val + 1 < n then i.val + 1 else 0, by split <;> omega⟩
  left i := by apply Fin.ext; simp only [Lift.physical]; split <;> split <;> omega
  right i := by apply Fin.ext; simp only [Lift.physical]; split <;> split <;> omega

theorem language_iff (w : List Bool) : Problem w ↔ Language w := by
  constructor
  · rintro ⟨_,read,n,h,r,rfl⟩
    let p := r.comp (r.comp ((cycle n).comp r))
    exact ⟨n,h,p.f,bij p,read,(equation h p).mp ⟨r,fun _ => rfl⟩⟩
  · rintro ⟨n,h,c,b,read,e⟩
    let t : Reduction.Target := ⟨n,h,pack c b⟩
    exact ⟨rows c,read,(Reduction.member_print t).mpr ((equation h t.table).mpr e)⟩

/-- Specialize to any given permutation, including noncanonical input words. -/
theorem on_table (h : 0 < n) (c : Fin n → Fin n) (b : Bij c) (w : List Bool)
    (read : Binary.parse w = some (rows c)) : Problem w ↔ Reachable h c := by
  let t : Reduction.Target := ⟨n,h,pack c b⟩
  have eq : Problem w ↔ Reduction.Member (rows c) := by
    simp [Problem,read]
  exact eq.trans ((Reduction.member_print t).trans (equation h t.table))

/-- The empty parse and unfinished rows are both NO. -/
theorem invalid (w : List Bool) (bad : Binary.parse w = none ∨ Binary.parse w = some []) :
    ¬ Problem w := by
  intro yes
  obtain ⟨n,h,c,_,read,_⟩ := (language_iff w).mp yes
  rw [read] at bad
  have len : (rows c).length = n := List.length_ofFn
  have empty : rows c = [] := by simpa using bad
  rw [empty,List.length_nil] at len
  omega

-- A single zero row can have two spellings. Neither an unpaired marker
-- nor a completed digit without a row terminator is a table.
#guard Binary.parse [] == some []
#guard Binary.parse [false] == some [0]
#guard Binary.parse [true,false,false] == some [0]
#guard Binary.parse [false,true] == none
#guard Binary.parse [false,true,true] == none
#guard Binary.parse [true,true,true,false,false,false,true,true,false] == some [2,0,1]

/-- Only the first T choices can affect a run of T steps. -/
def extend {T : Nat} (u : Fin T → Bool) (j : Nat) :=
  if h : j < T then u ⟨j,h⟩ else false

theorem finite_run (m : TapeMachine S A) (w : List Bool) (z : Nat → Bool) (T : Nat) :
    m.run w (extend (fun i : Fin T => z i.val)) T = m.run w z T := by
  suffices ∀ t ≤ T, m.run w (extend (fun i : Fin T => z i.val)) t = m.run w z t from
    this T (Nat.le_refl T)
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    rw [TapeMachine.run,TapeMachine.run,ih (by omega)]
    simp only [extend,dite_eq_left (show t < T from h)]

private theorem frozen (m : TapeMachine S A) (halt : S → Bool)
    (stop : ∀ s a b, halt s = true → m.step s a b = ⟨s,a,.stay⟩)
    (w : List Bool) (z : Nat → Bool) {t v : Nat}
    (done : halt (m.run w z t).state = true) (le : t ≤ v) :
    m.run w z v = m.run w z t := by
  induction le with
  | refl => rfl
  | step _ ih =>
    rw [TapeMachine.run,ih,TapeMachine.advance]
    have same (x : Nat) (f : Nat → A) : (fun j => if j = x then f x else f j) = f := by
      funext j
      split <;> simp_all only
    simp only [stop _ _ _ done,TapeMachine.position,same]

private def bound (c : Nat) : Nat → Poly
  | 0 => .lit c
  | k+1 => bound c k * (Poly.X + .lit 1)

private theorem time_eq (c k n : Nat) : (bound c k).val n = c * (n+1)^k := by
  induction k with
  | zero => simp [bound]
  | succ k ih => simp [bound,ih,Nat.pow_succ,Nat.mul_assoc]

/-- Look at one time T and use exactly T binary choices, with no existential
time parameter. All such runs must be halted at observation. -/
def FiniteNP (L : List Bool → Prop) : Prop :=
  ∃ (S A : Type) (m : TapeMachine S A) (halt : S → Bool) (c k : Nat),
    Function.Injective m.input ∧ (∀ b, m.input b ≠ m.blank) ∧
    (∀ s, m.accept s = true → halt s = true) ∧
    (∀ s a b, halt s = true → m.step s a b = ⟨s,a,.stay⟩) ∧
    ∀ w : List Bool,
      let T := c * (w.length+1)^k
      (∀ u : Fin T → Bool, halt (m.run w (extend u) T).state = true) ∧
      (L w ↔ ∃ u : Fin T → Bool, m.accept (m.run w (extend u) T).state = true)

private theorem observe (m : TapeMachine S A) (halt : S → Bool)
    (yes : ∀ s, m.accept s = true → halt s = true)
    (stop : ∀ s a b, halt s = true → m.step s a b = ⟨s,a,.stay⟩)
    (w : List Bool) (T : Nat) (done : ∀ z, halt (m.run w z T).state = true) :
    (∃ z t, m.accept (m.run w z t).state = true) ↔
      ∃ u : Fin T → Bool, m.accept (m.run w (extend u) T).state = true := by
  constructor
  · rintro ⟨z,t,a⟩
    refine ⟨fun i => z i.val,?_⟩
    rw [finite_run]
    by_cases le : t ≤ T
    · rwa [frozen m halt stop w z (yes _ a) le]
    · rwa [frozen m halt stop w z (done z) (show T ≤ t by omega)] at a
  · rintro ⟨u,a⟩
    exact ⟨extend u,T,a⟩

theorem finite_iff (L : List Bool → Prop) : Decides L ↔ FiniteNP L := by
  constructor
  · rintro ⟨S,A,m,halt,q,inj,ne,yes,stop,all,ok⟩
    obtain ⟨c,k,env⟩ := q.envelope
    refine ⟨S,A,m,halt,c,k,inj,ne,yes,stop,fun w => ?_⟩
    let T := c * (w.length+1)^k
    have atEnd (z : Nat → Bool) : halt (m.run w z T).state = true := by
      obtain ⟨t,le,done⟩ := all w z
      rwa [frozen m halt stop w z done (Nat.le_trans le (env w.length))]
    exact ⟨fun u => atEnd (extend u),(ok w).trans (observe m halt yes stop w T atEnd)⟩
  · rintro ⟨S,A,m,halt,c,k,inj,ne,yes,stop,spec⟩
    have atEnd (w : List Bool) (z : Nat → Bool) :
        halt (m.run w z (c * (w.length+1)^k)).state = true := by
      have done := (spec w).1 (fun i => z i.val)
      rwa [finite_run] at done
    exact ⟨S,A,m,halt,bound c k,inj,ne,yes,stop,fun w z =>
      ⟨_,Nat.le_of_eq (time_eq c k w.length).symm,atEnd w z⟩,
      fun w => (spec w).2.trans (observe m halt yes stop w _ (atEnd w)).symm⟩

/-- Only one fixed choice sequence is used to read the deterministic result.
The time depends on input length alone. -/
def FiniteMap (f : List Bool → List Bool) : Prop :=
  ∃ (S A : Type) (m : TapeMachine S A) (c k : Nat),
    Function.Injective m.input ∧ (∀ b, m.input b ≠ m.blank) ∧
    (∀ s a, m.step s a false = m.step s a true) ∧
    (∀ s a b, m.accept s = true → m.step s a b = ⟨s,a,.stay⟩) ∧
    ∀ w : List Bool,
      let r := m.run w (fun _ => false) (c * (w.length+1)^k)
      m.accept r.state = true ∧ r.head = 0 ∧ r.tape = (m.initial (f w)).tape

theorem map_iff (f : List Bool → List Bool) : Writes f ↔ FiniteMap f := by
  constructor
  · rintro ⟨S,A,m,q,inj,ne,det,stop,ok⟩
    obtain ⟨c,k,env⟩ := q.envelope
    refine ⟨S,A,m,c,k,inj,ne,det,stop,fun w => ?_⟩
    obtain ⟨t,le,out⟩ := ok w
    have a := out (fun _ => false)
    dsimp only
    rw [frozen m m.accept stop w (fun _ => false) a.1 (Nat.le_trans le (env w.length))]
    exact a
  · rintro ⟨S,A,m,c,k,inj,ne,det,stop,ok⟩
    refine ⟨S,A,m,bound c k,inj,ne,det,stop,fun w =>
      ⟨_,Nat.le_of_eq (time_eq c k w.length).symm,fun z => ?_⟩⟩
    have fixed (t : Nat) : m.run w z t = m.run w (fun _ => false) t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [TapeMachine.run,TapeMachine.run,ih,TapeMachine.advance,TapeMachine.advance]
        cases z t <;> simp only [det]
    dsimp only
    rw [fixed]
    exact ok w

/-- Blanks outside the input and beyond the last write rule out oversized outputs. -/
theorem output_length (f : List Bool → List Bool) (h : Writes f) :
    ∃ c k : Nat, ∀ w : List Bool, (f w).length ≤ max w.length (c * (w.length+1)^k) := by
  obtain ⟨S,A,m,c,k,_,ne,_,_,ok⟩ := (map_iff f).mp h
  refine ⟨c,k,fun w => ?_⟩
  let z := fun _ : Nat => false
  let T := c * (w.length+1)^k
  let j := max w.length T
  have far (t : Nat) (le : t ≤ j) : (m.run w z t).tape j = m.blank := by
    induction t with
    | zero =>
      have lt : ¬ j < w.length := by unfold j; omega
      simp only [TapeMachine.run,TapeMachine.initial,dite_eq_right lt]
    | succ t ih =>
      have lt : j ≠ (m.run w z t).head := by have := m.head_le w z t; omega
      rw [TapeMachine.run,TapeMachine.advance]
      simp only [ite_eq_right lt,ih (by omega)]
  by_cases lt : j < (f w).length
  · have eq := congrFun (ok w).2.2 j
    have e : m.input ((f w)[j]) = m.blank := by
      rw [← far T (Nat.le_max_right _ _)]
      simpa only [TapeMachine.initial,dite_eq_left lt] using eq.symm
    exact False.elim (ne _ e)
  exact Nat.le_of_not_gt lt

/-- Demand a valid, canonically printed permutation on every input. Both
the bit-language test and the displayed equation use that same output. -/
theorem finite_complete :
    FiniteNP Language ∧
    ∀ L, FiniteNP L → ∃ f, FiniteMap f ∧ ∀ w,
      (L w ↔ Language (f w)) ∧
      ∃ (n : Nat) (h : 0 < n) (c : Fin n → Fin n),
        Bij c ∧ f w = Binary.encode (rows c) ∧ (L w ↔ Reachable h c) := by
  have eq : Problem = Language := funext fun w => propext (language_iff w)
  constructor
  · rw [← eq]
    exact (finite_iff Problem).mp unrestricted_np_complete.1
  intro L h
  obtain ⟨S,A,m,q,ok⟩ := ((finite_iff L).mpr h).recognized
  obtain ⟨p,write,spec⟩ := physical_reduction m q
  refine ⟨_,(map_iff _).mp write,fun w => ?_⟩
  obtain ⟨_,ans,table⟩ := spec w
  exact ⟨(ok w).trans (ans.trans (language_iff _)),(p w).degree,(p w).positive,
    (p w).table.f,bij _,rfl,
    (ok w).trans (table.trans (equation (p w).positive (p w).table))⟩

#print axioms equation
#print axioms language_iff
#print axioms on_table
#print axioms invalid
#print axioms finite_run
#print axioms finite_iff
#print axioms map_iff
#print axioms output_length
#print axioms finite_complete

end TreeTime.DefinitionAudit
