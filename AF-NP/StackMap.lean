import StackCopy
import StackPrims

/-!
Compilation of a tree map. Stacks 0, 1 and 2 hold the reversed output
prefix, the saved input and the remaining list. The body works only above
these three stacks. Its polynomial is applied to an upper bound on the
size of the pair consisting of the original input and a single item.
-/
namespace TreeTime.Stack
namespace MapCode

open Poly

def init (a : Cmd) := move ;; (clone 0 1 2 3).shift ;; a.shift.shift

def step (b : Cmd) :=
  .pop 2 ;; splitCmd.shift.shift ;; swap.shift.shift ;; clone 1 4 5 6 ;;
  swap.shift.shift.shift ;; join.shift.shift.shift ;; b.shift.shift.shift ;;
  .push 0 true ;; transfer 3 0

def loop (b : Cmd) := Cmd.loop 2 (some false) (step b)

def finish := Cmd.push 0 false ;; clear.shift ;; .pop 2 ;; transfer 0 1 ;; up

def code (a b : Cmd) := init a ;; loop b ;; finish

theorem code_det {a b : Cmd} (ha : a.Det) (hb : b.Det) : (code a b).Det :=
  ⟨⟨move_det,(clone_det ..).shift,ha.shift.shift⟩,
    ⟨trivial,splitCmd_det.shift.shift,swap_det.shift.shift,clone_det ..,
      swap_det.shift.shift.shift,join_det.shift.shift.shift,hb.shift.shift.shift,
      trivial,transfer_det ..⟩,
    trivial,clear_det.shift,trivial,transfer_det ..,up_det⟩

private theorem init_run {a : Cmd} {x y : D} {n : Nat}
    (h : Run a (x.bits ::: empty) (y.bits ::: empty) n) :
    Run (init a) (x.bits ::: empty) ([] ::: x.bits ::: y.bits ::: empty)
      (21*x.size+5+n) := by
  have f := move_run x.bits [] empty
  have g := (dup_run x.bits).shift []
  simp at f g
  exact (f.seq (g.seq ((h.shift x.bits).shift []))).mono (by omega)

private theorem clone_input (acc x t i : Bits) :
    Run (clone 1 4 5 6) (acc ::: x ::: t ::: i ::: empty)
      (acc ::: x ::: t ::: i ::: x ::: empty) (13*x.length+3) := by
  have f := clone_run 1 4 5 6 (acc ::: x ::: t ::: i ::: [] ::: empty)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  simp only [cons_succ,cons_zero,put_succ,put_zero] at f
  simpa only [cons_empty] using f

private theorem step_run {b : Cmd} {x i y : D} {n : Nat}
    (h : Run b ((D.pair x i).bits ::: empty) (y.bits ::: empty) n) (acc : Bits) (t : D) :
    Run (step b) (acc ::: x.bits ::: (D.pair i t).bits ::: empty)
      ((y.bits.reverse ++ true :: acc) ::: x.bits ::: t.bits ::: empty)
      (120*(i.size+t.size+x.size)+64+n+4*y.size) := by
  have drop := Run.pop 2 (acc ::: x.bits ::: (D.pair i t).bits ::: empty)
  have cut := ((splitCmd_run i t.bits empty).shift x.bits).shift acc
  have keep := ((swap_run i.bits t.bits empty).shift x.bits).shift acc
  have copy := clone_input acc x.bits t.bits i.bits
  have order := (((swap_run i.bits x.bits empty).shift t.bits).shift x.bits).shift acc
  have pair := (((join_run x i).shift t.bits).shift x.bits).shift acc
  have body := ((h.shift t.bits).shift x.bits).shift acc
  have tag := Run.push 0 true (acc ::: x.bits ::: t.bits ::: y.bits ::: empty)
  have save := transfer_run 3 0 (by decide) ((true :: acc) ::: x.bits ::: t.bits ::: y.bits ::: empty)
  simp [D.bits] at drop
  simp at cut keep copy order tag save
  exact (drop.seq (cut.seq (keep.seq (copy.seq (order.seq (pair.seq (body.seq
    (tag.seq save)))))))).mono (by omega)

private theorem finish_run {z : Bits} {y : D} (eq : y.bits.reverse = false :: z) (x : D) :
    Run finish (z ::: x.bits ::: [false] ::: empty) (y.bits ::: empty)
      (12*y.size+2*x.size+6) := by
  have tag := Run.push 0 false (z ::: x.bits ::: [false] ::: empty)
  simp [← eq] at tag
  have erase := (clear_run x.bits ([false] ::: empty)).shift y.bits.reverse
  have drop := Run.pop 2 (y.bits.reverse ::: [] ::: [false] ::: empty)
  have rev := transfer_run 0 1 (by decide) (y.bits.reverse ::: [] ::: empty)
  simp only [cons_zero,cons_succ,put_zero,put_succ] at rev
  have reset := up_run [] y.bits empty
  simp at erase drop rev reset
  exact (tag.seq (erase.seq (drop.seq (rev.seq reset)))).mono (by omega)

/-- The extra unit at each step pays for the loop guard. -/
def charge (m : Poly) (q : Prog) (bq : Poly) :=
  let u := X + m + lit 1
  lit 120 * u + lit 65 + subst u bq + lit 4 * subst u q.bound

/-- The final leaf bit is inserted only once, on leaving the loop. -/
private theorem loop_run {b : Cmd} {q : Prog} {bq : Poly}
    (h : ∀ a : D, Run b (a.bits ::: empty) ((q.eval a).bits ::: empty) (bq.val a.size))
    (x : D) (m : Poly) (l : List D) (acc : Bits) (lim : (D.list l).size ≤ m.val x.size) :
    ∃ z, (D.list (l.map (fun i => q.eval (.pair x i)))).bits.reverse ++ acc = false :: z ∧
      Run (loop b) (acc ::: x.bits ::: (D.list l).bits ::: empty)
        (z ::: x.bits ::: [false] ::: empty) (l.length * (charge m q bq).val x.size + 1) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul]
    exact ⟨acc,rfl,.done rfl⟩
  | cons i l ih =>
    simp only [D.list,D.size] at lim
    obtain ⟨z,eq,rest⟩ := ih ((q.eval (.pair x i)).bits.reverse ++ true :: acc) (by omega)
    refine ⟨z,?_,?_⟩
    · simpa only [List.map_cons,D.list,D.bits,List.reverse_cons,List.reverse_append,
        List.append_assoc,List.singleton_append] using eq
    · have r := step_run (h (.pair x i)) acc (D.list l)
      refine Run.mono (Run.more (by simp [D.bits]) r rest) ?_
      have le : (D.pair x i).size ≤ x.size + m.val x.size + 1 := by rw [D.size]; omega
      have work := bq.mono le
      have out := Nat.le_trans (q.cost_bound (.pair x i)) (q.bound.mono le)
      rw [List.length_cons,Nat.succ_mul l.length]
      simp only [charge,val_add,val_subst,val]
      omega

def budget (p q : Prog) (bp bq : Poly) :=
  lit 23 * X + lit 12 + bp + p.bound * charge p.bound q bq +
    lit 12 * (Prog.map p q).bound

theorem code_run {a b : Cmd} {p q : Prog} {bp bq : Poly}
    (ha : ∀ x : D, Run a (x.bits ::: empty) ((p.eval x).bits ::: empty) (bp.val x.size))
    (hb : ∀ x : D, Run b (x.bits ::: empty) ((q.eval x).bits ::: empty) (bq.val x.size))
    (x : D) : Run (code a b) (x.bits ::: empty) (((Prog.map p q).eval x).bits ::: empty)
      ((budget p q bp bq).val x.size) := by
  have source := p.cost_bound x
  have lim : (p.eval x).size ≤ p.bound.val x.size := by omega
  obtain ⟨z,eq,body⟩ := loop_run hb x p.bound (p.eval x).items [] (by simpa using lim)
  rw [List.append_nil] at eq
  rw [D.list_items] at body
  have final := finish_run (y := (Prog.map p q).eval x) eq x
  refine ((init_run (ha x)).seq (body.seq final)).mono ?_
  have total := Nat.mul_le_mul_right ((charge p.bound q bq).val x.size)
    (Nat.le_trans (p.eval x).items_length lim)
  have out := (Prog.map p q).cost_bound x
  simp only [budget,val_add,val]
  omega

end MapCode

theorem built_map (p q : Prog) (hp : Built p) (hq : Built q) : Built (.map p q) := by
  obtain ⟨a,bp,da,ha⟩ := hp
  obtain ⟨b,bq,db,hb⟩ := hq
  exact ⟨MapCode.code a b,MapCode.budget p q bp bq,MapCode.code_det da db,
    MapCode.code_run ha hb⟩

#print axioms built_map

end TreeTime.Stack
