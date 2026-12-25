import GraphSAT
import TableCheck
import FiniteSearch

/-!
A uniform family of three-literal constraints for arbitrary raw tables.
A prefix records that a row of R has some marked column before its index.
Distinct rows cannot mark the same column. A second matrix S must contain
all products of two marked arrows. A mismatching output forbids the
corresponding pair of marks in R and S. The argument includes empty inputs
and places no promise on the range or the injectivity of the input.
-/
namespace MemberSAT
open GraphSAT GraphSlots Lift
variable {n : Nat}

abbrev Var (n : Nat) := Unit ⊕ (Fin n × (Fin (n+1) ⊕ (Bool × Fin n)))
abbrev Clause (n : Nat) :=
  Bool ⊕ ((Bool × Fin n) ⊕ ((Fin n × Fin n) ⊕ (Pos × Fin n × Fin n × Fin n)))

def one : Var n := .inl ()
def seen (i : Fin n) (j : Fin (n+1)) : Var n := .inr (i,.inl j)
def mark (i j : Fin n) : Var n := .inr (i,.inr (false,j))
def square (i j : Fin n) : Var n := .inr (i,.inr (true,j))

/-- The two units pin one variable to true and reject degree zero.
Only the final family reads the table, at one specified row. -/
def formulaAt (c : Fin n → Nat) : Formula (Var n) (Clause n)
  | .inl b => fun _ => (one,b && decide (n = 0))
  | .inr (.inl (false,i)) => fun _ => (seen i 0,true)
  | .inr (.inl (true,i)) => fun _ => (seen i (Fin.last n),false)
  | .inr (.inr (.inl (i,j))) =>
      three (seen i j.succ,true) (seen i j.castSucc,false) (mark i j,false)
  | .inr (.inr (.inr (.left,i,j,k))) =>
      three (mark i k,true) (mark j k,true) (one,decide (i ≠ j))
  | .inr (.inr (.inr (.mid,i,j,k))) =>
      three (mark i j,true) (mark j k,true) (square i k,false)
  | .inr (.inr (.inr (.right,i,j,k))) =>
      three (mark i j,true) (square (physical j) k,true) (one,decide (c i ≠ k.val))

def formula (c : List Nat) : Formula (Var c.length) (Clause c.length) :=
  formulaAt (fun i => c[i.val])

def assign (R : Perm (Fin n)) : Var n → Bool
  | .inl _ => true
  | .inr (i,.inl j) => decide ((R.f i).val < j.val)
  | .inr (i,.inr (false,j)) => decide (R.f i = j)
  | .inr (i,.inr (true,j)) => decide (R.f (R.f i) = j)

theorem complete {c : Fin n → Nat} (pos : 0 < n) (R : Perm (Fin n))
    (ok : ∀ i, c i = (R.f (R.f (physical (R.f i)))).val) :
    Sat (formulaAt c) := by
  refine ⟨assign R,?_⟩
  rintro (b | (⟨b,i⟩ | (⟨i,j⟩ | ⟨p,i,j,k⟩)))
  · simp [formulaAt,evalLit,one,assign,Nat.ne_of_gt pos]
  · cases b <;> simp [formulaAt,evalLit,seen,assign]
  · simp [formulaAt,three,evalLit,seen,mark,assign,Fin.ext_iff]
    omega
  · cases p with
    | left =>
      simp [formulaAt,three,evalLit,mark,one,assign]
      by_cases h : R.f i = k
      · by_cases e : R.f j = k
        · exact .inr (.inr (R.inj (h.trans e.symm)))
        exact .inr (.inl e)
      exact .inl h
    | mid =>
      simp [formulaAt,three,evalLit,mark,square,assign]
      by_cases h : R.f i = j
      · by_cases e : R.f j = k <;> simp [h,e]
      exact .inl h
    | right =>
      simp [formulaAt,three,evalLit,mark,square,one,assign]
      by_cases h : R.f i = j
      · by_cases e : R.f (R.f (physical j)) = k
        · simp [ok,h,e]
        exact .inr (.inl e)
      exact .inl h

private theorem someMark {a : Var n → Bool} (i : Fin n)
    (first : a (seen i 0) = false) (last : a (seen i (Fin.last n)) = true)
    (step : ∀ j : Fin n, a (seen i j.succ) = false ∨
      a (seen i j.castSucc) = true ∨ a (mark i j) = true) :
    ∃ j, a (mark i j) = true := by
  have found (k : Nat) (hk : k < n+1) (yes : a (seen i ⟨k,hk⟩) = true) :
      ∃ j, a (mark i j) = true := by
    induction k with
    | zero => exact Bool.false_ne_true (first.symm.trans yes) |>.elim
    | succ k ih =>
      let j : Fin n := ⟨k,Nat.lt_of_succ_lt_succ hk⟩
      rcases step j with no | prev | here
      · exact Bool.false_ne_true (no.symm.trans yes) |>.elim
      · exact ih (by omega) prev
      · exact ⟨j,here⟩
  exact found n (Nat.lt_succ_self _) last

theorem sound {c : Fin n → Nat} (h : Sat (formulaAt c)) :
    0 < n ∧ ∃ R : Perm (Fin n), ∀ i, c i = (R.f (R.f (physical (R.f i)))).val := by
  obtain ⟨a,ok⟩ := h
  have top : a one = true := by simpa [evalLit,formulaAt] using ok (.inl false)
  have pos : 0 < n := by
    have e := ok (.inl true)
    simp [evalLit,formulaAt,top] at e
    omega
  have total (i : Fin n) : ∃ j, a (mark i j) = true := by
    apply someMark
    · simpa [formulaAt,evalLit] using ok (.inr (.inl (false,i)))
    · simpa [formulaAt,evalLit] using ok (.inr (.inl (true,i)))
    · intro j
      simpa [formulaAt,evalLit,three] using ok (.inr (.inr (.inl (i,j))))
  let f (i : Fin n) := (Completion.select (Cover.fin n) _ (total i)).val
  have mf (i : Fin n) : a (mark i (f i)) = true :=
    (Completion.select (Cover.fin n) _ (total i)).property
  have inj : Function.Injective f := by
    intro i j e
    have mj : a (mark j (f i)) = true := e.symm ▸ mf j
    simpa [formulaAt,three,evalLit,top,mf i,mj] using
      ok (.inr (.inr (.inr (.left,i,j,f i))))
  have sf (i : Fin n) : a (square i (f (f i))) = true := by
    simpa [formulaAt,three,evalLit,mf] using
      ok (.inr (.inr (.inr (.mid,i,f i,f (f i)))))
  obtain ⟨g,l,r⟩ := Completion.inverseOf (Cover.fin n) f
    ⟨inj,Completion.onto (List.finRange n) List.mem_finRange inj⟩
  refine ⟨pos,⟨f,g,l,r⟩,fun i => ?_⟩
  simpa [formulaAt,three,evalLit,top,mf,sf] using
    ok (.inr (.inr (.inr (.right,i,f i,f (f (physical (f i)))))))

theorem correct (c : List Nat) : Reduction.Member c ↔ Sat (formula c) := by
  constructor
  · rintro ⟨n,pos,R,e⟩
    have h : c.length = n := by rw [e,List.length_ofFn]
    subst n
    refine complete pos R ?_
    intro i
    exact (List.ext_getElem_iff.mp e).2 i.val i.isLt (by simp) |>.trans
      (List.getElem_ofFn _)
  · intro h
    obtain ⟨pos,R,eq⟩ := sound h
    refine ⟨c.length,pos,R,List.ext_getElem (by simp) ?_⟩
    intro i hi _
    rw [List.getElem_ofFn]
    exact eq ⟨i,hi⟩

/-- Explicit enumerations fix the printed order independently of c. -/
def singleton : Cover Unit := ⟨[()],by simp,by intro i; simp⟩

def vars (n : Nat) : Cover (Var n) :=
  combine singleton (cross (Cover.fin n) (combine (Cover.fin (n+1)) (cross bits (Cover.fin n))))

def clauses (n : Nat) : Cover (Clause n) :=
  let ids := Cover.fin n
  combine bits (combine (cross bits ids) (combine (cross ids ids)
    (cross positions (cross ids (cross ids ids)))))

theorem variable_count (n : Nat) :
    (vars n).xs.length = 1 + n * (n + 1 + 2 * n) := by
  simp only [vars,combine_length,cross_length,singleton,bits,Cover.fin,
    List.length_ofFn,List.length_cons,List.length_nil]

theorem clause_count (n : Nat) :
    (clauses n).xs.length = 2 + 2 * n + n * n + 3 * n * n * n := by
  simp only [clauses,combine_length,cross_length,bits,positions,Cover.fin,
    List.length_ofFn,List.length_cons,List.length_nil]
  simp only [← Nat.add_assoc,← Nat.mul_assoc]

#print axioms correct
#print axioms variable_count
#print axioms clause_count
end MemberSAT
