import CountBase
import MemberUniform

/-!
Counting membership for arbitrary raw tables. In the decision formula,
the endpoints of each prefix and the test for an incorrect output
already fix all auxiliary bits once the permutation is known.
-/
namespace Count
open TreeTime CircuitSAT GraphSAT

def memberCNF (c : List Nat) : CNF := TableCNF.encode c

theorem member_time : P D.table (fun c => (memberCNF c).code) := TableCNF.uniform

namespace Matrix
open MemberSAT Lift
variable {n : Nat} {c : Fin n → Nat} {a : Var n → Bool}

private def Valid (c : Fin n → Nat) (a : Var n → Bool) :=
  ∀ q, Gate.Satisfied a (formulaAt c q)

private theorem valid (R : Perm (Fin n)) (pos : 0 < n)
    (eq : ∀ i, c i = (R.f (R.f (physical (R.f i)))).val) :
    Valid c (assign R) := by
  rintro (b | (⟨b,i⟩ | (⟨i,j⟩ | ⟨p,i,j,k⟩)))
  · simp [Gate.Satisfied,formulaAt,evalLit,one,assign,Nat.ne_of_gt pos]
  · cases b <;> simp [Gate.Satisfied,formulaAt,evalLit,seen,assign]
  · simp [Gate.Satisfied,formulaAt,three,evalLit,seen,mark,assign,Fin.ext_iff]
    omega
  · cases p with
    | left =>
      simp [Gate.Satisfied,formulaAt,three,evalLit,mark,one,assign]
      by_cases h : R.f i = k
      · by_cases e : R.f j = k
        · exact .inr (.inr (R.inj (h.trans e.symm)))
        exact .inr (.inl e)
      exact .inl h
    | mid =>
      simp [Gate.Satisfied,formulaAt,three,evalLit,mark,square,assign]
      by_cases h : R.f i = j <;> by_cases e : R.f j = k <;> simp [h,e]
    | right =>
      simp [Gate.Satisfied,formulaAt,three,evalLit,mark,square,one,assign]
      by_cases h : R.f i = j <;> by_cases e : R.f (R.f (physical j)) = k <;>
        simp [h,e,eq]

-- Each change from false to true requires a mark inside the interval.
private theorem interval (ok : Valid c a) (i : Fin n) (x y : Fin (n+1))
    (le : x.val ≤ y.val) (lo : a (seen i x) = false) (hi : a (seen i y) = true) :
    ∃ j : Fin n, x.val ≤ j.val ∧ j.val < y.val ∧ a (mark i j) = true := by
  obtain ⟨y,hy⟩ := y
  change x.val ≤ y at le
  induction le with
  | refl => exact (Bool.false_ne_true (lo.symm.trans hi)).elim
  | @step k hk ih =>
    let j : Fin n := ⟨k,by omega⟩
    have step := ok (.inr (.inr (.inl (i,j))))
    have now : a (seen i j.succ) = true := hi
    simp [Gate.Satisfied,formulaAt,three,evalLit,now] at step
    rcases step with prev | here
    · obtain ⟨t,l,r,h⟩ := ih (by omega) prev
      exact ⟨t,l,Nat.lt_succ_of_lt r,h⟩
    · exact ⟨j,hk,Nat.lt_succ_self _,here⟩

private theorem first (ok : Valid c a) (i : Fin n) : a (seen i 0) = false := by
  simpa [Gate.Satisfied,formulaAt,evalLit] using ok (.inr (.inl (false,i)))

private theorem last (ok : Valid c a) (i : Fin n) : a (seen i (Fin.last n)) = true := by
  simpa [Gate.Satisfied,formulaAt,evalLit] using ok (.inr (.inl (true,i)))

private theorem total (ok : Valid c a) (i : Fin n) : ∃ j, a (mark i j) = true := by
  obtain ⟨j,_,_,h⟩ := interval ok i _ _ (Nat.zero_le _) (first ok i) (last ok i)
  exact ⟨j,h⟩

private theorem prefixes (ok : Valid c a) (i p : Fin n)
    (unique : ∀ j, a (mark i j) = true → p = j) (k : Fin (n+1)) :
    decide (p.val < k.val) = a (seen i k) := by
  cases e : a (seen i k) with
  | true =>
    obtain ⟨j,_,lt,h⟩ := interval ok i _ _ (Nat.zero_le _) (first ok i) e
    rw [unique j h,decide_eq_true lt]
  | false =>
    obtain ⟨j,le,_,h⟩ := interval ok i _ _ (Nat.le_of_lt_succ k.isLt) e (last ok i)
    rw [unique j h,decide_eq_false (Nat.not_lt.mpr le)]

private theorem ontoPhysical (x : Fin n) : ∃ j, physical j = x := by
  refine ⟨⟨if x.val + 1 < n then x.val + 1 else 0, by split <;> omega⟩, Fin.ext ?_⟩
  simp only [physical]
  split <;> split <;> omega

private theorem top (ok : Valid c a) : a one = true := by
  simpa [Gate.Satisfied,formulaAt,evalLit] using ok (.inl false)

private theorem sameRow (ok : Valid c a) {i j k : Fin n}
    (hi : a (mark i k) = true) (hj : a (mark j k) = true) : i = j := by
  simpa [Gate.Satisfied,formulaAt,three,evalLit,top ok,hi,hj] using
    ok (.inr (.inr (.inr (.left,i,j,k))))

private theorem output (ok : Valid c a) {i j k : Fin n}
    (m : a (mark i j) = true) (s : a (square (physical j) k) = true) :
    c i = k.val := by
  simpa [Gate.Satisfied,formulaAt,three,evalLit,top ok,m,s] using
    ok (.inr (.inr (.inr (.right,i,j,k))))

-- Every column is hit by the selected permutation. Thus no row can
-- contain an extra mark. Every square row occurs in an output test.
private theorem recover (ok : Valid c a) (R : Perm (Fin n))
    (mf : ∀ i, a (mark i (R.f i)) = true) :
    (0 < n ∧ ∀ i, c i = (R.f (R.f (physical (R.f i)))).val) ∧ assign R = a := by
  have pos : 0 < n := by
    have h := ok (.inl true)
    simp [Gate.Satisfied,formulaAt,evalLit,top ok] at h
    omega
  have unique (i j : Fin n) (h : a (mark i j) = true) : R.f i = j := by
    have e : a (mark (R.g j) j) = true := by simpa using mf (R.g j)
    rw [sameRow ok h e,R.right]
  have sf (i : Fin n) : a (square i (R.f (R.f i))) = true := by
    simpa [Gate.Satisfied,formulaAt,three,evalLit,mf] using
      ok (.inr (.inr (.inr (.mid,i,R.f i,R.f (R.f i)))))
  refine ⟨⟨pos,fun i => output ok (mf i) (sf (physical (R.f i)))⟩,?_⟩
  funext v
  rcases v with ⟨⟩ | ⟨i,j | ⟨b,j⟩⟩
  · exact (top ok).symm
  · exact prefixes ok i _ (unique i) j
  cases b
  · change decide (R.f i = j) = a (mark i j)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact ⟨fun h => h ▸ mf i,unique i j⟩
  · change decide (R.f (R.f i) = j) = a (square i j)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    refine ⟨fun h => h ▸ sf i,fun h => ?_⟩
    obtain ⟨k,rfl⟩ := ontoPhysical i
    have m : a (mark (R.g k) k) = true := by simpa using mf (R.g k)
    exact Fin.ext ((output ok m (sf (physical k))).symm.trans (output ok m h))

private def parse (ok : Valid c a) :
    {R : Perm (Fin n) //
      (0 < n ∧ ∀ i, c i = (R.f (R.f (physical (R.f i)))).val) ∧ assign R = a} := by
  let f (i : Fin n) := (Completion.select (Cover.fin n) _ (total ok i)).val
  have mf (i : Fin n) : a (mark i (f i)) = true :=
    (Completion.select (Cover.fin n) _ (total ok i)).property
  have inj : Function.Injective f := by
    intro i j e
    exact sameRow ok (mf i) (e.symm ▸ mf j)
  let g := Completion.inverseOf (Cover.fin n) f
    ⟨inj,Completion.onto (List.finRange n) List.mem_finRange inj⟩
  let R : Perm (Fin n) := ⟨f,g.val,g.property.1,g.property.2⟩
  exact ⟨R,recover ok R mf⟩

private theorem assign_inj : Function.Injective (@assign n) := by
  intro R S h
  apply Perm.ext
  intro i
  simpa [mark,assign] using congrFun h (mark i (S.f i))

end Matrix

open Matrix

/-- The original uniform table formula has one satisfying assignment per
solution, including the convention of no solutions in degree zero. -/
def memberIso (c : List Nat) : Iso (RowSol c) (SatRows (memberCNF c)) :=
  let row : Fin c.length → Nat := fun i => c[i.val]
  let write (R : RowSol c) : SatRows (memberCNF c) :=
    ⟨MemberSAT.assign R.val,valid (c := row) R.val R.property.1 R.property.2⟩
  let read (s : SatRows (memberCNF c)) := parse (c := row) (a := s.val) s.property
  { toFun := write
    invFun := fun s => ⟨(read s).val,(read s).property.1⟩
    left := fun R => Subtype.ext (assign_inj (read (write R)).property.2)
    right := fun s => Subtype.ext (read s).property.2 }

namespace ClauseNet
open GraphSAT.Pos
variable (a : CNF)

-- Fix the output of each clause to true. The final NAND equation is
-- then equivalent to satisfaction of that clause.
private def wires (s : a.V → Bool) : a.W → Bool
  | .inl (x,b) => s x ^^ b
  | .inr (q,i) =>
    let t := evalLit s (a.f q left) || evalLit s (a.f q mid)
    three t (!t) true i

private theorem neg (s : a.V → Bool) (q : a.Q) (i : Pos) :
    wires a s (a.neg q i) = !evalLit s (a.f q i) := by
  simp only [wires,CNF.neg,evalLit]
  cases s (a.f q i).1 <;> cases (a.f q i).2 <;> rfl

private theorem test (s : a.V → Bool) (q : a.Q) (i : Pos) :
    (a.test (.inr (.inl (q,i)))).Holds (wires a s) ↔
      (i = right → Gate.Satisfied s (a.f q)) := by
  cases i <;> simp only [CNF.test,Gate.Holds,neg,Gate.Satisfied] <;> simp only [wires,three]
  all_goals
    cases evalLit s (a.f q left) <;> cases evalLit s (a.f q mid) <;>
      cases evalLit s (a.f q right) <;> decide

private theorem holds (s : a.V → Bool) :
    (∀ g, (a.test g).Holds (wires a s)) ↔ ∀ q, Gate.Satisfied s (a.f q) := by
  constructor
  · intro h q
    exact (test a s q right).mp (h _) rfl
  · rintro h (x | ⟨q,i⟩ | q)
    · simp [CNF.test,Gate.Holds,wires]
    · exact (test a s q i).mpr (fun _ => h q)
    · rfl

private def inputs (v : a.W → Bool) (x : a.V) := v (.inl (x,false))

private theorem forced (v : a.W → Bool) (h : ∀ g, (a.test g).Holds v) :
    wires a (inputs a v) = v := by
  let s := inputs a v
  have src (x : a.V) (b : Bool) : wires a s (.inl (x,b)) = v (.inl (x,b)) := by
    cases b
    · simp [wires,s,inputs]
    · have hp : v (.inl (x,true)) = !(s x && s x) := h (.inl x)
      simp [hp,wires]
  have args (q : a.Q) (i : Pos) : wires a s (a.neg q i) = v (a.neg q i) := src _ _
  funext w
  change wires a s w = _
  rcases w with ⟨x,b⟩ | ⟨q,i⟩
  · exact src x b
  have first := (test a s q left).mpr (by simp)
  have second := (test a s q mid).mpr (by simp)
  simp only [CNF.test,Gate.Holds,args] at first second
  have l := first.trans (h (.inr (.inl (q,left)))).symm
  rw [l] at second
  cases i
  · exact l
  · exact second.trans (h (.inr (.inl (q,mid)))).symm
  · exact (show v (.inr (q,right)) = true from h (.inr (.inr q))).symm

end ClauseNet

/-- Every declared variable survives as a wire, including unused variables.
The complement and clause wires are uniquely determined. -/
def cnfIso (a : CNF) : Iso (SatRows a) (Labellings a.net) where
  toFun s := ⟨ClauseNet.wires a s.val,(ClauseNet.holds a s.val).mpr s.property⟩
  invFun v := ⟨ClauseNet.inputs a v.val,by
    apply (ClauseNet.holds a _).mp
    rw [ClauseNet.forced a v.val v.property]
    exact v.property⟩
  left s := Subtype.ext (funext fun x => by
    change ClauseNet.inputs a (ClauseNet.wires a s.val) x = s.val x
    simp [ClauseNet.inputs,ClauseNet.wires])
  right v := Subtype.ext (ClauseNet.forced a v.val v.property)

#print axioms memberIso
#print axioms member_time
#print axioms cnfIso
end Count
