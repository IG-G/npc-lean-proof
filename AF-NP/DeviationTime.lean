import TableDeviation
import ArithTime
import MemberUniform
import NPTime

/-!
The deviation of a table is computed by one uniform program, so the
restricted language of Section 8 of the decision paper is in NP: on top of
the certificate for image membership, the bound on the deviation is a test
on the input alone, carried out by a fixed program in polynomial time.

The restriction is conjoined with image membership by replacing the
formula of `table_formula` with an unsatisfiable formula when the test
fails, which keeps the single-formula shape that `NP` requires.
-/
namespace TreeTime
open Reduction

namespace P
variable {X : Type} {e : X → D}

private theorem pn (n : Nat) : P e (fun _ => D.num n) := P.const e _

private theorem pick {α : Sort u} {b : Bool} {x y : α} (h : b = true) :
    (if b = true then x else y) = x := by simp [h]

private theorem pickNo {α : Sort u} {b : Bool} {x y : α} (h : b = false) :
    (if b = true then x else y) = y := by simp [h]

/-- Equality of unary numbers is equality of the numbers. -/
private theorem numEq (a b : Nat) : (decide (D.num a = D.num b)) = decide (a = b) := by
  by_cases q : a = b
  · rw [decide_eq_true (congrArg D.num q), decide_eq_true q]
  · rw [decide_eq_false (fun w => q (D.num_inj w)), decide_eq_false q]

private theorem flagCount {A : Type} (l : List A) (p : A → Bool) :
    (l.flatMap (fun i => List.replicate (if p i then 1 else 0) D.nil)).length =
      (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.filter_cons]
    by_cases h : p i
    · simp [h]; omega
    · simp [h]

/-- One fixed program counts the positions at which the table agrees with
neither the identity nor the successor map. -/
theorem deviation_time (c : X → List Nat) (h : P e (fun x => D.table (c x))) :
    P e (fun x => D.num (deviation (c x))) := by
  have len : P e (fun x => D.num (c x).length) := by
    have b := h.length
    simpa only [List.length_map] using b
  have flags := P.flatMap (A := fun x => Fin (c x).length)
    (fun x => (Lift.Cover.fin (c x).length).xs)
    (fun x i => Key.fin (c x).length i)
    (fun x i => List.replicate (if deviates (c x) i then 1 else 0) D.nil)
    len.range ?_
  · refine (flags.length).cast (fun x => ?_)
    exact congrArg D.num (flagCount (Lift.Cover.fin (c x).length).xs (deviates (c x)))
  intro Y r u i he hi
  have hc : P u (fun y => D.list ((c (r y)).map D.num)) := h.pull r he
  have hn := len.pull r he
  have lt (y : Y) : (i y).val < ((c (r y)).map D.num).length := by
    rw [List.length_map]; exact (i y).isLt
  have entry : P u (fun y => D.num ((c (r y))[(i y).val]'(i y).isLt)) :=
    (P.read hc hi lt).cast (fun y => by rw [List.getElem_map])
  have hi' : P u (fun y => D.num (i y).val) := hi
  have modv : P u (fun y => D.num (((i y).val + 1) % (c (r y)).length)) := by
    refine ((hi'.succ.eq hn).cond (pn 0) hi'.succ).cast (fun y => ?_)
    have bound := (i y).isLt
    rw [numEq]
    by_cases q : (i y).val + 1 = (c (r y)).length
    · rw [pick (decide_eq_true q), q, Nat.mod_self]
    · rw [pickNo (decide_eq_false q), Nat.mod_eq_of_lt (by omega)]
  refine (((entry.eq hi').cond (pn 0) ((entry.eq modv).cond (pn 0) (pn 1))).cast
    (fun y => ?_))
  rw [numEq, numEq]
  change _ = D.list (List.replicate (if deviates (c (r y)) (i y) then 1 else 0) D.nil)
  unfold deviates
  by_cases q : (c (r y))[(i y).val]'(i y).isLt = (i y).val
  · rw [pick (decide_eq_true q),
      show decide (¬_ ∧ _) = false from decide_eq_false (fun w => w.1 q)]
    rfl
  · by_cases w : (c (r y))[(i y).val]'(i y).isLt = ((i y).val + 1) % (c (r y)).length
    · rw [pickNo (decide_eq_false q), pick (decide_eq_true w),
        show decide (_ ∧ ¬_) = false from decide_eq_false (fun z => z.2 w)]
      rfl
    · rw [pickNo (decide_eq_false q), pickNo (decide_eq_false w),
        show decide (¬_ ∧ ¬_) = true from decide_eq_true ⟨q, w⟩]
      rfl

/-- The restriction itself is decided by one fixed program. -/
theorem within_time (p q : Nat) (c : X → List Nat) (h : P e (fun x => D.table (c x))) :
    P e (fun x => D.bit (decide (Within p q (c x)))) := by
  have len : P e (fun x => D.num (c x).length) := by
    have b := h.length
    simpa only [List.length_map] using b
  exact ((deviation_time c h).pow q).le (len.pow p)

end P

namespace FalseCNF

private def unitCover : Lift.Cover Unit := ⟨[()], by simp, by intro i; simp⟩
private def boolCover : Lift.Cover Bool :=
  ⟨[false, true], by decide, by intro i; cases i <;> simp⟩

/-- A fixed unsatisfiable formula: one variable asked to be both true and false. -/
def cnf : CNF where
  V := Unit
  Q := Bool
  v := Key.unit
  q := Key.bits
  vars := unitCover
  clauses := boolCover
  f q _ := ((), q)

theorem unsat : ¬ GraphSAT.Sat cnf.f := by
  rintro ⟨a, sat⟩
  have yes := sat false
  have no := sat true
  simp only [cnf, GraphSAT.evalLit] at yes no
  cases w : a () <;> rw [w] at yes no <;> simp at yes no

#print axioms unsat
end FalseCNF

/-- Conjoining a test on the input alone with any language in NP. -/
theorem NP.restrict {X : Type} {e : X → D} {L : X → Prop} {t : X → Bool}
    (np : NP e L) (test : P e (fun x => D.bit (t x))) :
    NP e (fun x => L x ∧ t x = true) := by
  obtain ⟨g, hg, ok⟩ := (NP_iff e L).mp np
  refine (NP_iff e _).mpr ⟨fun x => if t x then g x else FalseCNF.cnf, ?_, ?_⟩
  · refine (test.cond hg (P.const e FalseCNF.cnf.code)).cast (fun x => ?_)
    cases w : t x <;> simp [w]
  · intro x
    show L x ∧ t x = true ↔ GraphSAT.Sat (if t x = true then g x else FalseCNF.cnf).f
    by_cases w : t x = true
    · rw [P.pick w]
      exact ⟨fun h => (ok x).mp h.1, fun h => ⟨(ok x).mpr h, w⟩⟩
    · rw [P.pickNo (Bool.eq_false_iff.mpr w)]
      exact ⟨fun h => absurd h.2 w, fun h => absurd h FalseCNF.unsat⟩

#print axioms P.deviation_time
#print axioms P.within_time
#print axioms NP.restrict
end TreeTime
