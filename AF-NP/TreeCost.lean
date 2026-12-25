import TreeMachine

/-!
Cost of programs on binary trees. The evaluator produces both an output
and a charge. Its first projection is the original semantics. We count
constructor visits, tree comparisons, argument copying and list traversal.
The model permits linking a new node to existing children in one step.
No bound on the number of folds or maps is imposed on the input. Their
nesting depth is fixed by the finite program.
-/
namespace TreeTime

/-- Polynomials with nonnegative integer coefficients, written as expressions. -/
inductive Poly where
  | X
  | lit (n : Nat)
  | add (p q : Poly)
  | mul (p q : Poly)

namespace Poly

instance : Add Poly := ⟨Poly.add⟩
instance : Mul Poly := ⟨Poly.mul⟩

@[simp] def val : Poly → Nat → Nat
  | .X, x => x
  | .lit n, _ => n
  | .add p q, x => p.val x + q.val x
  | .mul p q, x => p.val x * q.val x

@[simp] theorem val_add (p q : Poly) (x : Nat) :
    (p + q).val x = p.val x + q.val x := rfl

@[simp] theorem val_mul (p q : Poly) (x : Nat) :
    (p * q).val x = p.val x * q.val x := rfl

def subst (q : Poly) : Poly → Poly
  | .X => q
  | .lit n => .lit n
  | .add a b => subst q a + subst q b
  | .mul a b => subst q a * subst q b

@[simp] theorem val_subst (q p : Poly) (x : Nat) :
    (subst q p).val x = p.val (q.val x) := by
  induction p <;> simp_all [subst]

theorem mono (p : Poly) {m n : Nat} (h : m ≤ n) : p.val m ≤ p.val n := by
  induction p with
  | X => exact h
  | lit k => exact Nat.le_refl k
  | add _ _ ih jh => exact Nat.add_le_add ih jh
  | mul _ _ ih jh => exact Nat.mul_le_mul ih jh

theorem envelope (p : Poly) : ∃ c k : Nat, ∀ n : Nat, p.val n ≤ c * (n + 1)^k := by
  induction p with
  | X => exact ⟨1,1,fun n => by simp⟩
  | lit c => exact ⟨c,0,fun _ => by simp⟩
  | add a b ih jh =>
    obtain ⟨c,k,h⟩ := ih
    obtain ⟨d,l,g⟩ := jh
    refine ⟨c+d,k+l,fun n => ?_⟩
    rw [val, Nat.add_mul]
    exact Nat.add_le_add
      (Nat.le_trans (h n) (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_right (by omega) (Nat.le_add_right k l))))
      (Nat.le_trans (g n) (Nat.mul_le_mul_left d
        (Nat.pow_le_pow_right (by omega) (Nat.le_add_left l k))))
  | mul a b ih jh =>
    obtain ⟨c,k,h⟩ := ih
    obtain ⟨d,l,g⟩ := jh
    refine ⟨c*d,k+l,fun n => ?_⟩
    rw [val, Nat.pow_add, Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (h n) (g n)

end Poly

namespace D

theorem size_pos (a : D) : 0 < a.size := by cases a <;> simp

theorem clip_le (cap y : D) : (clip cap y).size ≤ cap.size := by
  unfold clip
  split
  · assumption
  · exact cap.size_pos

theorem projection (a : D) : a.fst.size ≤ a.size ∧ a.snd.size ≤ a.size := by
  cases a <;> simp <;> omega

theorem items_length (a : D) : a.items.length ≤ a.size := by
  induction a with
  | nil => simp
  | pair i b _ ih => simp only [items, List.length_cons, size]; omega

theorem item_size (a : D) {i : D} (h : i ∈ a.items) : i.size ≤ a.size := by
  induction a with
  | nil => contradiction
  | pair j b _ ih =>
    rw [items, List.mem_cons] at h
    rw [size]
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

end D

namespace Prog

def mapRun (body : D → D × Nat) (x : D) : List D → D × Nat
  | [] => (.nil, 1)
  | i :: is =>
    let a := D.pair x i
    let y := body a
    let z := mapRun body x is
    (.pair y.1 z.1, y.2 + z.2 + a.size + y.1.size + 2)

def foldRun (step : D → D × Nat) (x cap : D) : List D → D → D × Nat
  | [], s => (s, 1)
  | i :: is, s =>
    let a := D.pair x (.pair i s)
    let y := step a
    let z := foldRun step x cap is (D.clip cap y.1)
    (z.1, y.2 + z.2 + a.size + cap.size + y.1.size + 3)

/-- The first projection is the computed value. The second projection
charges each subcomputation once and only the branch actually taken.
Comparisons and truncations are charged for scanning both operands. -/
def run : Prog → D → D × Nat
  | .arg, x => (x,x.size + 1)
  | .nil, _ => (.nil,1)
  | .pair a b, x =>
    let u := run a x
    let v := run b x
    (.pair u.1 v.1, u.2 + v.2 + u.1.size + v.1.size + 1)
  | .fst a, x =>
    let u := run a x
    (u.1.fst, u.2 + u.1.size + 1)
  | .snd a, x =>
    let u := run a x
    (u.1.snd, u.2 + u.1.size + 1)
  | .eq a b, x =>
    let u := run a x
    let v := run b x
    (.bit (decide (u.1 = v.1)), u.2 + v.2 + u.1.size + v.1.size + 4)
  | .branch c yes no, x =>
    let u := run c x
    let v := if u.1 = D.bit true then run yes x else run no x
    (v.1, u.2 + v.2 + u.1.size + 4)
  | .comp g f, x =>
    let u := run f x
    let v := run g u.1
    (v.1, u.2 + v.2 + u.1.size + 1)
  | .map xs body, x =>
    let u := run xs x
    let v := mapRun (run body) x u.1.items
    (v.1, u.2 + u.1.size + v.2 + 1)
  | .fold xs init cap step, x =>
    let u := run xs x
    let v := run init x
    let w := run cap x
    let z := foldRun (run step) x w.1 u.1.items v.1
    (z.1, u.2 + u.1.size + v.2 + v.1.size + w.2 + w.1.size + z.2 + 1)

def cost (p : Prog) (x : D) := (p.run x).2

private theorem map_value (body : D → D × Nat) (x : D) (is : List D) :
    (mapRun body x is).1 = D.list (is.map fun i => (body (.pair x i)).1) := by
  induction is <;> simp_all [mapRun]

private theorem fold_value (step : D → D × Nat) (x cap : D) (is : List D) (s : D) :
    (foldRun step x cap is s).1 =
      is.foldl (fun t i => D.clip cap (step (.pair x (.pair i t))).1) s := by
  induction is generalizing s <;> simp_all [foldRun]

theorem run_value (p : Prog) (x : D) : (p.run x).1 = p.eval x := by
  induction p generalizing x with
  | branch c yes no hc hy hn =>
    simp only [run, eval, hc]
    split <;> simp_all
  | _ => simp_all [run, map_value, fold_value]

private theorem map_bound (body : D → D × Nat) (x : D) (is : List D)
    (A B : Nat)
    (input : ∀ i ∈ is, (D.pair x i).size ≤ A)
    (charge : ∀ a : D, a.size ≤ A → (body a).2 + (body a).1.size ≤ B) :
    (mapRun body x is).2 + (mapRun body x is).1.size ≤
      (B + B + A + 3) * is.length + 2 := by
  induction is with
  | nil => simp [mapRun]
  | cons i is ih =>
    have h := input i (by simp)
    have b := charge _ h
    have r := ih (fun j hj => input j (List.mem_cons.mpr (.inr hj)))
    simp only [mapRun, D.size, List.length_cons, Nat.mul_succ] at *
    omega

-- The cap is compared with each new state. It is never changed by the step.
private theorem fold_bound (step : D → D × Nat) (x cap : D) (is : List D) (s : D)
    (A B L : Nat) (lim : cap.size ≤ L) (init : s.size ≤ L)
    (input : ∀ i ∈ is, ∀ t : D, t.size ≤ L → (D.pair x (.pair i t)).size ≤ A)
    (charge : ∀ a : D, a.size ≤ A → (step a).2 + (step a).1.size ≤ B) :
    (foldRun step x cap is s).2 + (foldRun step x cap is s).1.size ≤
      (B + A + L + 3) * is.length + L + 1 := by
  induction is generalizing s with
  | nil => simp [foldRun]; omega
  | cons i is ih =>
    have h := input i (by simp) s init
    have b := charge _ h
    have r := ih _ (Nat.le_trans (D.clip_le cap (step (.pair x (.pair i s))).1) lim)
      (fun j hj => input j (List.mem_cons.mpr (.inr hj)))
    simp only [foldRun, D.size, List.length_cons, Nat.mul_succ] at *
    omega

open Poly

/-- An explicit polynomial computed from the program alone. For a map
or fold, substitute an upper bound on the body input into its polynomial,
then multiply by a bound on the number of items. -/
def bound : Prog → Poly
  | .arg => X + X + lit 1
  | .nil => lit 2
  | .pair a b => (a.bound + b.bound) * lit 2 + lit 2
  | .fst a | .snd a => a.bound + a.bound + lit 1
  | .eq a b => a.bound + b.bound + lit 7
  | .branch c yes no => c.bound + yes.bound + no.bound + lit 4
  | .comp g f => f.bound + subst f.bound g.bound + lit 1
  | .map xs body =>
    let m := xs.bound
    let a := X + m + lit 1
    let b := subst a body.bound
    (b + b + a + lit 3) * m + m + lit 3
  | .fold xs init cap step =>
    let m := xs.bound
    let l := init.bound + cap.bound
    let a := X + m + l + lit 2
    let b := subst a step.bound
    (b + a + l + lit 3) * m + m + l + l + lit 2

private theorem run_bound (p : Prog) (x : D) :
    (p.run x).2 + (p.run x).1.size ≤ p.bound.val x.size := by
  induction p generalizing x with
  | arg => simp [run, bound]; omega
  | nil => simp [run, bound]
  | pair a b ha hb =>
    have := ha x
    have := hb x
    simp only [run, bound, D.size, val_add, val]
    omega
  | fst a ha =>
    have := ha x
    have := (a.run x).1.projection
    simp only [run, bound, val_add, val]
    omega
  | snd a ha =>
    have := ha x
    have := (a.run x).1.projection
    simp only [run, bound, val_add, val]
    omega
  | eq a b ha hb =>
    have := ha x
    have := hb x
    have bits (b : Bool) : (D.bit b).size ≤ 3 := by cases b <;> decide
    simp only [run, bound, val_add, val]
    have := bits (decide ((a.run x).1 = (b.run x).1))
    omega
  | branch c yes no hc hy hn =>
    have := hc x
    have := hy x
    have := hn x
    simp only [run, bound, val_add, val]
    split <;> omega
  | comp g f hg hf =>
    have b := hf x
    have := Nat.le_trans (hg (f.run x).1) (g.bound.mono
      (show (f.run x).1.size ≤ f.bound.val x.size from by omega))
    simp only [run, bound, val_add, val_subst, val]
    omega
  | map xs body hx hb =>
    let m := xs.bound.val x.size
    let a := x.size + m + 1
    let b := body.bound.val a
    have h : (xs.run x).2 + (xs.run x).1.size ≤ m := hx x
    have l := (xs.run x).1.items_length
    have e := map_bound body.run x (xs.run x).1.items a b (by
      intro i hi
      have := (xs.run x).1.item_size hi
      rw [D.size]
      unfold a
      omega) (fun d hd => Nat.le_trans (hb d) (body.bound.mono hd))
    have mult := Nat.mul_le_mul_left (b + b + a + 3)
      (show (xs.run x).1.items.length ≤ m from by omega)
    simp only [run, bound, val_add, val_subst, val]
    dsimp only [b, a, m] at e mult
    omega
  | fold xs init cap step hx hi hc hs =>
    let m := xs.bound.val x.size
    let l := init.bound.val x.size + cap.bound.val x.size
    let a := x.size + m + l + 2
    let b := step.bound.val a
    have h : (xs.run x).2 + (xs.run x).1.size ≤ m := hx x
    have h' : (init.run x).2 + (init.run x).1.size +
        ((cap.run x).2 + (cap.run x).1.size) ≤ l := Nat.add_le_add (hi x) (hc x)
    have len := (xs.run x).1.items_length
    have e := fold_bound step.run x (cap.run x).1 (xs.run x).1.items (init.run x).1
      a b l (by omega) (by omega) (by
        intro i mem t ht
        have := (xs.run x).1.item_size mem
        simp only [D.size]
        unfold a
        omega) (fun d hd => Nat.le_trans (hs d) (step.bound.mono hd))
    have mult := Nat.mul_le_mul_left (b + a + l + 3)
      (show (xs.run x).1.items.length ≤ m from by omega)
    simp only [run, bound, val_add, val_subst, val]
    dsimp only [b, a, l, m] at e mult
    omega

theorem cost_bound (p : Prog) (x : D) :
    p.cost x + (p.eval x).size ≤ p.bound.val x.size := by
  rw [← run_value, cost]
  exact run_bound p x

theorem polynomial (p : Prog) :
    ∃ c k : Nat, ∀ x : D, p.cost x + (p.eval x).size ≤ c * (x.size + 1)^k := by
  obtain ⟨c,k,h⟩ := p.bound.envelope
  exact ⟨c,k,fun x => Nat.le_trans (p.cost_bound x) (h x.size)⟩

#print axioms run_value
#print axioms cost_bound
#print axioms polynomial

end Prog
end TreeTime
