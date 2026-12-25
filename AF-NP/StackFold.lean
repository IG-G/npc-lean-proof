import StackFoldStep

/-! Polynomial time for a compiled fold. The initial state can exceed
the cap, so the common step input bound includes both sizes. -/
namespace TreeTime.Stack
namespace Folding
open Poly

def start (xs init cap : Cmd) :=
  clone 0 1 2 3 ;; cap.shift ;; clone 0 2 3 4 ;; init.shift.shift ;;
  clone 0 3 4 5 ;; xs.shift.shift.shift

def loop (p : Cmd) := Cmd.loop 3 (some false) (step p)

def endFold := Cmd.pop 3 ;; clear ;; clear.shift ;; transfer 2 1 ;; transfer 1 0

def code (xs init cap p : Cmd) := start xs init cap ;; loop p ;; endFold

theorem code_det {xs init cap p : Cmd} (a : xs.Det) (b : init.Det) (c : cap.Det) (d : p.Det) :
    (code xs init cap p).Det :=
  ⟨⟨clone_det ..,c.shift,clone_det ..,b.shift.shift,clone_det ..,a.shift.shift.shift⟩,
    step_det d,trivial,clear_det,clear_det.shift,transfer_det ..,transfer_det ..⟩

private theorem start_run {a b d : Cmd} {x r s c : D} {u v w : Nat}
    (hr : Run a (x.bits ::: empty) (r.bits ::: empty) u)
    (hs : Run b (x.bits ::: empty) (s.bits ::: empty) v)
    (hc : Run d (x.bits ::: empty) (c.bits ::: empty) w) :
    Run (start a b d) (x.bits ::: empty) (frame x c s r) (39*x.size+9+u+v+w) := by
  have p := dup_run x.bits
  have q := clone_run 0 2 3 4 (x.bits ::: c.bits ::: [] ::: empty)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  have t := clone_run 0 3 4 5 (x.bits ::: c.bits ::: s.bits ::: [] ::: empty)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  simp only [cons_zero,put_succ,put_zero] at q t
  simp only [D.bits_length,cons_empty] at p q t
  have e := (hs.shift c.bits).shift x.bits
  have f := ((hr.shift s.bits).shift c.bits).shift x.bits
  exact (p.seq ((hc.shift x.bits).seq (q.seq (e.seq (t.seq f))))).mono (by omega)

private theorem end_run (x c s : D) :
    Run endFold (frame x c s .nil) (s.bits ::: empty)
      (2*x.size+2*c.size+8*s.size+5) := by
  have p := Run.pop 3 (x.bits ::: c.bits ::: s.bits ::: [false] ::: empty)
  have q := clear_run x.bits (c.bits ::: s.bits ::: empty)
  have r := (clear_run c.bits (s.bits ::: empty)).shift []
  have u := transfer_run 2 1 (by decide) ([] ::: [] ::: s.bits ::: empty)
  have v := transfer_run 1 0 (by decide) ([] ::: s.bits.reverse ::: empty)
  simp only [cons_zero,cons_succ,put_zero,put_succ] at u v
  simp at p q r u v
  exact (p.seq (q.seq (r.seq (u.seq v)))).mono (by omega)

def update (p : Prog) (x c s i : D) := D.clip c (p.eval (.pair x (.pair i s)))

def perItem (m l : Poly) (p : Prog) (b : Poly) :=
  let u := X + m + l + lit 2
  lit 200 * (u + l + subst u p.bound) + subst u b + lit 1

private theorem loop_run {cmd : Cmd} {p : Prog} {b : Poly}
    (body : ∀ a : D, Run cmd (a.bits ::: empty) ((p.eval a).bits ::: empty) (b.val a.size))
    (x c : D) (m l : Poly) (hcap : c.size ≤ l.val x.size)
    (xs : List D) (s : D) (hr : (D.list xs).size ≤ m.val x.size) (hs : s.size ≤ l.val x.size) :
    Run (loop cmd) (frame x c s (D.list xs))
      (frame x c (xs.foldl (update p x c) s) .nil)
      (xs.length * (perItem m l p b).val x.size + 1) := by
  induction xs generalizing s with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul]
    exact .done rfl
  | cons i xs ih =>
    let a := D.pair x (.pair i s)
    simp only [D.list,D.size] at hr
    have le : a.size ≤ x.size + m.val x.size + l.val x.size + 2 := by
      simp only [a,D.size]; omega
    have bound := Nat.le_trans (p.cost_bound a) (p.bound.mono le)
    have time := b.mono le
    have run := step_run x c s i (D.list xs) (p.eval a) (body a)
    have rest := ih (update p x c s i) (by omega) (Nat.le_trans (D.clip_le c _) hcap)
    refine Run.mono (Run.more (by simp [frame,D.bits]) run rest) ?_
    rw [List.length_cons,Nat.succ_mul xs.length]
    simp only [perItem,val_add,val_subst,val]
    omega

def budget (xs init cap p : Prog) (a b c d : Poly) :=
  let work := perItem xs.bound (init.bound + cap.bound) p d
  lit 41 * X + lit 15 + a + b + c + xs.bound * work + lit 2 * cap.bound +
    lit 8 * (Prog.fold xs init cap p).bound

theorem code_run {xs init cap p : Prog} {a b c d : Poly} {i j k t : Cmd}
    (hi : ∀ x : D, Run i (x.bits ::: empty) ((xs.eval x).bits ::: empty) (a.val x.size))
    (hj : ∀ x : D, Run j (x.bits ::: empty) ((init.eval x).bits ::: empty) (b.val x.size))
    (hk : ∀ x : D, Run k (x.bits ::: empty) ((cap.eval x).bits ::: empty) (c.val x.size))
    (ht : ∀ x : D, Run t (x.bits ::: empty) ((p.eval x).bits ::: empty) (d.val x.size))
    (x : D) : Run (code i j k t) (x.bits ::: empty)
      (((Prog.fold xs init cap p).eval x).bits ::: empty)
      ((budget xs init cap p a b c d).val x.size) := by
  have u := xs.cost_bound x
  have v := init.cost_bound x
  have w := cap.cost_bound x
  have lim : (xs.eval x).size ≤ xs.bound.val x.size := by omega
  have r := loop_run ht x (cap.eval x) xs.bound (init.bound + cap.bound)
    (by rw [val_add]; omega) (xs.eval x).items (init.eval x)
    (by rw [D.list_items]; exact lim) (by rw [val_add]; omega)
  rw [D.list_items] at r
  have h := start_run (hi x) (hj x) (hk x)
  have f := end_run x (cap.eval x) ((Prog.fold xs init cap p).eval x)
  refine (h.seq (r.seq f)).mono ?_
  have out := (Prog.fold xs init cap p).cost_bound x
  have total := Nat.mul_le_mul_right ((perItem xs.bound (init.bound + cap.bound) p d).val x.size)
    (Nat.le_trans (xs.eval x).items_length lim)
  simp only [budget,val_add,val]
  omega

end Folding

theorem built_fold {xs init cap p : Prog} (a : Built xs) (b : Built init) (c : Built cap)
    (d : Built p) : Built (.fold xs init cap p) := by
  obtain ⟨i,u,di,hi⟩ := a
  obtain ⟨j,v,dj,hj⟩ := b
  obtain ⟨k,w,dk,hk⟩ := c
  obtain ⟨t,z,dt,ht⟩ := d
  exact ⟨Folding.code i j k t,Folding.budget xs init cap p u v w z,
    Folding.code_det di dj dk dt,Folding.code_run hi hj hk ht⟩

#print axioms built_fold
end TreeTime.Stack
