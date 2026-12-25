import CoverTime
import FiniteSearch

/-! Uniform bounded scans on arbitrary finite sets with injective names. -/
namespace TreeTime
open Completion
open scoped Classical

structure Space where
  A : Type
  k : Key A
  l : Lift.Cover A

namespace Space
def code (s : Space) := s.k.pack s.l.xs
def tab (s : Space) (f : s.A → D) := s.k.tab s.l.xs f
def fn (s : Space) (f : s.A → s.A) := s.tab (fun i => s.k (f i))
def sq (s : Space) : Space := ⟨_,s.k.prod s.k,GraphSlots.cross s.l s.l⟩
def phases (s : Space) : Space :=
  ⟨_,s.k.prod Key.bits,GraphSlots.cross s.l GraphSlots.bits⟩
def flags (s : Space) (f : s.A → Bool) := s.tab (fun i => D.bit (f i))

theorem size (s : Space) (i : s.A) : (s.k i).size ≤ s.code.size :=
  D.mem_size (List.mem_map.mpr ⟨i,s.l.all i,rfl⟩)

def cap (s : Space) (b : D) := s.tab (fun _ => b)

theorem tab_size (s : Space) (f : s.A → D) (b : D) (h : ∀ i, (f i).size ≤ b.size) :
    (s.tab f).size ≤ (s.cap b).size := by
  unfold cap tab Key.tab
  induction s.l.xs with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have := h i
    simp only [List.map_cons,D.list,D.size] at ih ⊢
    omega

theorem fn_size (s : Space) (f : s.A → s.A) :
    (s.fn f).size ≤ (s.cap s.code).size := s.tab_size _ _ (fun i => s.size (f i))

theorem flags_size (s : Space) (f : s.A → Bool) :
    (s.flags f).size ≤ (s.cap (D.bit true)).size :=
  s.tab_size _ _ (fun i => by cases f i <;> decide)
end Space

noncomputable def truth (p : Prop) : D := .bit (decide p)

@[simp] theorem truth_true {p : Prop} (h : p) : truth p = D.bit true := by simp [truth,h]
@[simp] theorem truth_false {p : Prop} (h : ¬p) : truth p = D.bit false := by simp [truth,h]

variable {X : Type} {e : X → D}
namespace P
variable {p q : X → Prop} {a b : X → D}
theorem ite (h : P e (fun x => truth (p x))) (yes : P e a) (no : P e b) :
    P e (fun x => if p x then a x else b x) := by
  refine (P.cond (t := fun x => decide (p x)) h yes no).cast ?_
  intro x; by_cases t : p x <;> simp [t]

theorem neg (h : P e (fun x => truth (p x))) : P e (fun x => truth (¬ p x)) := by
  refine (h.ite (P.const e (.bit false)) (P.const e (.bit true))).cast ?_
  intro x; by_cases t : p x <;> simp [truth,t]

theorem conj (h : P e (fun x => truth (p x))) (g : P e (fun x => truth (q x))) :
    P e (fun x => truth (p x ∧ q x)) := by
  refine (h.ite g (P.const e (.bit false))).cast ?_
  intro x; by_cases t : p x <;> simp [truth,t]

theorem disj (h : P e (fun x => truth (p x))) (g : P e (fun x => truth (q x))) :
    P e (fun x => truth (p x ∨ q x)) := by
  refine (h.ite (P.const e (.bit true)) g).cast ?_
  intro x; by_cases t : p x <;> simp [truth,t]

theorem invBit {a : X → Bool} (h : P e (fun x => D.bit (a x))) :
    P e (fun x => D.bit (!(a x))) :=
  (h.cond (P.const e (.bit false)) (P.const e (.bit true))).cast
    (fun x => by cases a x <;> rfl)

theorem xorBit {a b : X → Bool} (h : P e (fun x => D.bit (a x)))
    (g : P e (fun x => D.bit (b x))) : P e (fun x => D.bit (a x ^^ b x)) :=
  (h.cond g.invBit g).cast (fun x => by cases a x <;> cases b x <;> rfl)

variable (s : X → Space)
theorem same (i j : ∀ x, (s x).A) (hi : P e (fun x => (s x).k (i x)))
    (hj : P e (fun x => (s x).k (j x))) :
    P e (fun x => truth (i x = j x)) := by
  refine (hi.eq hj).cast ?_
  intro x
  by_cases h : i x = j x
  · simp [truth,h]
  · have ne : (s x).k (i x) ≠ (s x).k (j x) := fun h' => h ((s x).k.inj h')
    simp [truth,h,ne]

theorem square (h : P e (fun x => (s x).code)) : P e (fun x => (s x).sq.code) :=
  P.cross (fun x => (s x).k) (fun x => (s x).k) (fun x => (s x).l) (fun x => (s x).l) h h

theorem phases (h : P e (fun x => (s x).code)) : P e (fun x => (s x).phases.code) :=
  P.cross (fun x => (s x).k) (fun _ => Key.bits) (fun x => (s x).l)
    (fun _ => GraphSlots.bits) h (P.const e _)

theorem cap (h : P e (fun x => (s x).code)) (g : P e b) :
    P e (fun x => (s x).cap (b x)) :=
  P.tab (fun x => (s x).k) (fun x => (s x).l) (fun x _ => b x) h
    (fun r _ _ hr _ => g.pull r hr)

theorem get (f : ∀ x, (s x).A → D) (i : ∀ x, (s x).A)
    (h : P e (fun x => (s x).tab (f x))) (hi : P e (fun x => (s x).k (i x))) :
    P e (fun x => f x (i x)) :=
  P.lookup (fun x => (s x).k) (fun x => (s x).l) f i h hi

theorem atFn (f : ∀ x, (s x).A → (s x).A) (i : ∀ x, (s x).A)
    (h : P e (fun x => (s x).fn (f x))) (hi : P e (fun x => (s x).k (i x))) :
    P e (fun x => (s x).k (f x (i x))) :=
  P.get s (fun x a => (s x).k (f x a)) i h hi

theorem build (f : ∀ x, (s x).A → D) (h : P e (fun x => (s x).code))
    (body : ∀ {Y : Type} (r : Y → X) (u : Y → D) (i : ∀ y, (s (r y)).A),
      P u (fun y => e (r y)) → P u (fun y => (s (r y)).k (i y)) →
      P u (fun y => f (r y) (i y))) : P e (fun x => (s x).tab (f x)) :=
  P.tab (fun x => (s x).k) (fun x => (s x).l) f h body

theorem buildFn (f : ∀ x, (s x).A → (s x).A) (h : P e (fun x => (s x).code))
    (body : ∀ {Y : Type} (r : Y → X) (u : Y → D) (i : ∀ y, (s (r y)).A),
      P u (fun y => e (r y)) → P u (fun y => (s (r y)).k (i y)) →
      P u (fun y => (s (r y)).k (f (r y) (i y)))) : P e (fun x => (s x).fn (f x)) :=
  P.build s (fun x i => (s x).k (f x i)) h body

theorem all (test : ∀ x, (s x).A → Prop) (h : P e (fun x => (s x).code))
    (body : ∀ {Y : Type} (r : Y → X) (u : Y → D) (i : ∀ y, (s (r y)).A),
      P u (fun y => e (r y)) → P u (fun y => (s (r y)).k (i y)) →
      P u (fun y => truth (test (r y) (i y)))) : P e (fun x => truth (∀ i, test x i)) := by
  have b := P.map (fun x => (s x).l.xs) (fun x => (s x).k.code)
    (fun x i => truth (test x i)) h body
  have c := P.map (fun x => (s x).l.xs) (fun x => (s x).k.code)
    (fun _ _ => D.bit true) h (fun _ u _ _ _ => P.const u _)
  refine (b.eq c).cast ?_
  intro x
  have testEq : D.list ((s x).l.xs.map (fun i => truth (test x i))) =
      D.list ((s x).l.xs.map (fun _ => D.bit true)) ↔ ∀ i, test x i := by
    constructor
    · intro he i
      have hy := congrArg D.items he
      simp only [D.items_list] at hy
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ((s x).l.all i)
      have w := congrArg (fun l => l[j]?) hy
      simp only [List.getElem?_map,List.getElem?_eq_getElem hj, Option.map_some] at w
      by_cases t : test x ((s x).l.xs[j])
      · exact t
      · simp [truth,t] at w
    · intro ht; simp [truth,ht]
  exact congrArg D.bit (decide_eq_decide.mpr testEq)

theorem swap (i j k : ∀ x, (s x).A) (hi : P e (fun x => (s x).k (i x)))
    (hj : P e (fun x => (s x).k (j x))) (hk : P e (fun x => (s x).k (k x))) :
    P e (fun x => (s x).k (Completion.swap (i x) (j x) (k x))) := by
  refine ((same s k i hk hi).ite hj ((same s k j hk hj).ite hi hk)).cast ?_
  intro x; unfold Completion.swap; split <;> first | rfl | split <;> rfl

theorem power (f : ∀ x, (s x).A → (s x).A) (i : ∀ x, (s x).A) {n : X → Nat}
    (h : P e (fun x => (s x).code)) (hf : P e (fun x => (s x).fn (f x)))
    (hi : P e (fun x => (s x).k (i x))) (hn : P e (fun x => D.num (n x))) :
    P e (fun x => (s x).k (it (f x) (i x) (n x))) := by
  refine (P.fold (fun x => List.replicate (n x) D.nil) (fun _ => id)
    (fun x => (s x).k.code) i (fun x a _ => f x a) ?_ hi h (fun x => (s x).size) ?_).cast ?_
  · simpa only [List.map_id_fun,D.num,id_eq] using hn
  · intro Y r u _ a hu _ ha
    exact P.atFn (s ∘ r) (fun y => f (r y)) a (hf.pull r hu) ha
  · intro x
    apply congrArg (s x).k.code
    induction n x with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ',List.foldl_append,it,ih]; rfl

theorem reach (f : ∀ x, (s x).A → (s x).A) (i j : ∀ x, (s x).A)
    (h : P e (fun x => (s x).code)) (hf : P e (fun x => (s x).fn (f x)))
    (hi : P e (fun x => (s x).k (i x))) (hj : P e (fun x => (s x).k (j x))) :
    P e (fun x => truth (Reach (f x) (i x) (j x))) := by
  let n (x : X) := (s x).l.xs.length
  have hn : P e (fun x => D.num (n x)) :=
    (P.length (xs := fun x => (s x).l.xs.map (s x).k.code) h).cast
      (fun x => by rw [List.length_map])
  let t (x : X) : Space := ⟨_,Key.fin (n x),Lift.Cover.fin (n x)⟩
  refine (P.all t (fun x k => it (f x) (i x) k.val ≠ j x) hn.range ?_).neg.cast ?_
  · intro Y r u k hu hk
    exact (P.same (s ∘ r) (fun y => it (f (r y)) (i (r y)) (k y).val)
      (fun y => j (r y)) (P.power (s ∘ r) (fun y => f (r y)) (fun y => i (r y))
      (n := fun y => (k y).val) (h.pull r hu) (hf.pull r hu) (hi.pull r hu) hk)
      (hj.pull r hu)).neg
  · intro x
    apply congrArg truth
    rw [reach_bounded (s x).l]
    apply propext
    constructor
    · intro no
      exact Classical.byContradiction fun bad =>
        no fun k eq => bad ⟨k.val,List.mem_range.mpr k.isLt,eq⟩
    · rintro ⟨k,hk,hk'⟩ bad
      exact bad ⟨k,List.mem_range.mp hk⟩ hk'

theorem full (f : ∀ x, (s x).A → (s x).A)
    (h : P e (fun x => (s x).code)) (hf : P e (fun x => (s x).fn (f x))) :
    P e (fun x => truth (Full (f x))) := by
  refine P.all (fun x => (s x).sq) (fun x ij => Reach (f x) ij.1 ij.2)
    (h.square s) ?_ |>.cast ?_
  · intro Y r u ij hu hij
    exact P.reach (s ∘ r) (fun y => f (r y)) (fun y => (ij y).1) (fun y => (ij y).2)
      (h.pull r hu) (hf.pull r hu) hij.fst hij.snd
  · intro x
    exact congrArg truth (propext ⟨fun a i j => a (i,j),fun a ij => a ij.1 ij.2⟩)

#print axioms reach
#print axioms full

end P
end TreeTime
