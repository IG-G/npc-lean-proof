import Tableau
import CircuitTime

/-! Generating the tableau from the input word. The polynomial clock and
the finite transition rule are fixed when the program is constructed.
No accepting time or choice sequence is supplied to the program. -/
namespace TreeTime
variable {X : Type} {e : X → D}

namespace TapeMachine
variable {S A : Type} (m : TapeMachine S A) [DecidableEq S] [DecidableEq A]

private theorem clock (p : Poly) {n : X → Nat} (h : P e (fun x => D.num (n x))) :
    P e (fun x => D.num (p.val (n x))) := by
  induction p with
  | X => exact h
  | lit k => exact P.const e (D.num k)
  | add p q hp hq =>
    unfold D.num at *
    refine (hp.append hq).cast ?_
    intro x
    simp
  | mul p q hp hq =>
    let l (x : X) := List.replicate (p.val (n x)) D.nil
    let r (x : X) := List.replicate (q.val (n x)) D.nil
    refine (P.flatMap l (fun _ => id) (fun x _ => r x)
      (hp.cast (fun x => by simp [l,D.num])) (fun s _ _ hu _ => hq.pull s hu)).cast ?_
    intro x
    unfold r l D.num
    rw [Poly.val]
    generalize p.val (n x) = k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ,List.flatMap_cons,Nat.succ_mul,Nat.add_comm,← List.replicate_append_replicate]
      exact congrArg D.list (congrArg (fun ys => _ ++ ys)
        (by simpa only [D.items_list] using congrArg D.items ih))

private theorem numEq {i j : X → Nat} (h : P e (fun x => D.num (i x)))
    (k : P e (fun x => D.num (j x))) :
    P e (fun x => D.bit (decide (i x = j x))) := by
  refine (h.eq k).cast ?_
  intro x
  by_cases eq : i x = j x
  · simp [eq]
  · simp [eq,show D.num (i x) ≠ D.num (j x) from fun t => eq (D.num_inj t)]

private theorem nextIndex {T : X → Nat} {i : ∀ x, Axis (T x)}
    (time : P e (fun x => D.num (T x))) (h : P e (fun x => D.num (i x).val)) :
    P e (fun x => D.num (next (i x)).val) := by
  refine ((numEq h time).cond h h.succ).cast ?_
  intro x
  by_cases eq : (i x).val = T x
  · simp [next,eq]
  · have lt : (i x).val + 1 < T x + 1 := by have := (i x).isLt; omega
    simp [next,lt,eq]

private theorem inside {w : X → List Bool} {j : X → Nat}
    (h : P e (fun x => word (w x))) (pos : P e (fun x => D.num (j x))) :
    P e (fun x => D.bit (decide (j x < (w x).length))) := by
  let ns (x) := (w x).length
  let data (x) := (Lift.Cover.fin (ns x)).xs.map (Key.fin (ns x)).code
  have list : P e (fun x => D.list (data x)) := (CircuitTime.wordLength.pull w h).range
  refine (((list.idxOf pos).eq list.length).eq (P.const e (.bit false))).cast ?_
  intro x
  by_cases lt : j x < (w x).length
  · have mem : D.num (j x) ∈ data x :=
      List.mem_map.mpr ⟨⟨j x,lt⟩,(Lift.Cover.fin (ns x)).all _,rfl⟩
    have ne : D.num ((data x).idxOf (D.num (j x))) ≠ D.num (data x).length :=
      fun h => Nat.ne_of_lt (List.idxOf_lt_length_iff.mpr mem) (D.num_inj h)
    simp [ne,lt]
  · have no : D.num (j x) ∉ data x := by
      intro mem
      obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
      have e : i.val = j x := D.num_inj eq
      exact lt (e ▸ i.isLt)
    simp [lt,List.idxOf_eq_length no]

private theorem readInput {w : X → List Bool} {j : X → Nat}
    (h : P e (fun x => word (w x))) (pos : P e (fun x => D.num (j x))) :
    P e (fun x => D.bit (inputBit (w x) (j x))) := by
  apply P.cases (inside h pos)
  · let r := @Subtype.val X (fun x => decide (j x < (w x).length) = true)
    have old := P.arg (fun y => e (r y))
    refine (CircuitTime.readBit (w ∘ r) _ (fun y => ⟨j (r y),of_decide_eq_true y.property⟩)
      (h.pull r old) (pos.pull r old)).cast ?_
    intro y
    simp only [inputBit,dite_eq_left (of_decide_eq_true y.property)]
    rfl
  · refine (P.const _ (.bit false)).cast ?_
    intro y
    simp [inputBit,of_decide_eq_false y.property]

theorem uniform (p : Poly) :
    Grid.Uniform word (fun w => m.square (p.val w.length) w) := by
  let n (w : List Bool) := p.val w.length
  have time := clock p CircuitTime.wordLength
  let k (w) := Key.fin (n w+1)
  let l (w) := Lift.Cover.fin (n w+1)
  let key (w) := (k w).prod (k w)
  let sites (w) := GraphSlots.cross (l w) (l w)
  have size := time.succ.range
  have grid := P.cross k k l l size size
  refine ⟨?_,grid,?_⟩
  · have tbl := P.cross key (fun _ => m.cellKey) sites (fun _ => m.cells) grid
      (P.const word (m.cellKey.pack m.cells.xs))
    exact P.combine k (fun w => (key w).prod m.cellKey) l
      (fun w => GraphSlots.cross (sites w) m.cells) size tbl
  · intro Y r u i hu hi j
    let t (y) := (i y).1
    let z (y) := (i y).2
    have ht : P u (fun y => D.num (t y).val) := hi.fst
    have hz : P u (fun y => D.num (z y).val) := hi.snd
    have lim : P u (fun y => D.num (n (r y))) := time.pull r hu
    cases j with
    | first => exact ht.isZero.tagged true
    | last => exact (numEq ht lim).tagged true
    | zero => exact hz.isZero.tagged true
    | live => exact (inside hu hz).tagged true
    | bit => exact (readInput hu hz).tagged true
    | choice => exact (ht.tagged false).tagged false
    | atCell d c =>
      have atPos : P u (fun y => key (r y) (loc (i y) d)) := by
        cases d with
        | prev => exact ht.pair hz.pred
        | here => exact hi
        | next => exact ht.pair (nextIndex (i := z) lim hz)
        | later => exact (nextIndex (i := t) lim ht).pair hz
      exact ((atPos.pair (P.const u (m.cellKey c))).tagged true).tagged false

#print axioms uniform
end TapeMachine

/-- The source of hardness can be any fixed nondeterministic one-tape
machine accepting by a polynomial clock. Finite states and alphabet are
given by explicit covers. The transition function is independent of
the input length. -/
theorem NP_of_machine {S A : Type} (m : TapeMachine S A) (p : Poly) :
    NP word (fun w => m.Accepts w (p.val w.length)) := by
  classical
  have h := Grid.np (fun w => m.stop.square (p.val w.length) w) (m.stop.uniform p)
    m.stop.ports m.stop.port_all m.stop.legal
  obtain ⟨a,code,ok⟩ := h
  exact ⟨a,code,fun w => (m.accepts_iff w _).trans (ok w)⟩

#print axioms NP_of_machine
end TreeTime
