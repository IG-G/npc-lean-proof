import ProfileComplete
import CompareClasses
import ComparePair
import CompareValid

/-! Uniform checks on encoded inputs. When an input type is recognized,
a program correct on that type can be guarded by its recognition test. -/
namespace Count.Profile.Member
open TreeTime TapeBridge
open scoped Classical

variable {X Y : Type} {e : X → TreeTime.D} {u : Y → TreeTime.D} {q r : X → Prop}

noncomputable def flag (p : Prop) : Bool := decide p

@[simp] theorem flag_iff (p : Prop) : flag p = true ↔ p := by simp [flag]

def Test (e : X → TreeTime.D) (q : X → Prop) : Prop := P e (fun x => D.bit (flag (q x)))

theorem word_inj : Function.Injective word := by
  intro u v eq
  have h := congrArg D.items eq
  simp only [word,D.items_list] at h
  exact (List.map_inj_right (fun x y => @Key.inj Bool Key.bits x y)).mp h

theorem frame_inj {a b c d : Bits} (h : frame a b = frame c d) : a = c ∧ b = d := by
  have k := congrArg Compare.splitWord h
  rwa [Compare.split_frame,Compare.split_frame,Prod.mk.injEq] at k

theorem Test.of_bool {b : X → Bool} (h : P e (fun x => D.bit (b x)))
    (law : ∀ x, b x = true ↔ q x) : Test e q :=
  h.cast fun x => congrArg D.bit (Bool.eq_iff_iff.mpr ((law x).trans (flag_iff _).symm))

theorem Test.congr (h : Test e q) (law : ∀ x, q x ↔ r x) : Test e r :=
  P.cast h fun x => congrArg (D.bit ∘ flag) (propext (law x))

theorem Test.pull (h : Test e q) (f : Y → X) (k : P u (fun y => e (f y))) :
    Test u (fun y => q (f y)) := P.pull h f k

theorem Test.eq {a b : X → TreeTime.D} (h : P e a) (k : P e b) : Test e (fun x => a x = b x) :=
  Test.of_bool (h.eq k) (fun _ => by simp)

theorem Test.same {a b : X → Bits}
    (h : P e (fun x => word (a x))) (k : P e (fun x => word (b x))) :
    Test e (fun x => a x = b x) :=
  (Test.eq h k).congr (fun _ => word_inj.eq_iff)

theorem Test.and (h : Test e q) (k : Test e r) : Test e (fun x => q x ∧ r x) := by
  refine (P.cond h k (P.const e (.bit false))).cast ?_
  intro x
  by_cases hx : q x <;> simp [flag,hx]

theorem Test.neg (h : Test e q) : Test e (fun x => ¬ q x) := by
  refine (P.cond h (P.const e (.bit false)) (P.const e (.bit true))).cast ?_
  intro x
  by_cases hx : q x <;> simp [flag,hx]

theorem Test.or (h : Test e q) (k : Test e r) : Test e (fun x => q x ∨ r x) :=
  (h.neg.and k.neg).neg.congr fun x => by simp [Classical.or_iff_not_imp_left]

theorem Test.image (f : Y → X) (p : Y → Prop)
    (domain : Test e (fun x => ∃ y, f y = x))
    (h : Test (fun y => e (f y)) p) :
    Test e (fun x => ∃ y, f y = x ∧ p y) := by
  obtain ⟨g,hg⟩ := h
  dsimp only at hg
  have run : P e (fun x => g.eval (e x)) := ⟨g,fun _ => rfl⟩
  refine (P.cond domain run (P.const e (.bit false))).cast ?_
  intro x
  by_cases hx : ∃ y, f y = x
  · rw [ite_eq_left ((flag_iff _).mpr hx)]
    obtain ⟨y,rfl⟩ := hx
    rw [hg]
    apply congrArg D.bit
    apply Bool.eq_iff_iff.mpr
    rw [flag_iff,flag_iff]
    refine ⟨fun hy => ⟨y,rfl,hy⟩,?_⟩
    rintro ⟨z,hz,hp⟩
    have same := hg z
    rw [hz,hg] at same
    exact (flag_iff _).mp ((Key.bits.inj same).trans ((flag_iff _).mpr hp))
  · have no : ¬ ∃ y, f y = x ∧ p y := fun ⟨y,hy,_⟩ => hx ⟨y,hy⟩
    simp [flag,hx,no]

structure Code (A : Type) where
  put : A → Bits
  inj : Function.Injective put
  valid : Test word (fun w => ∃ a, put a = w)

namespace Code
variable {A B : Type} (a : Code A) (b : Code B)

def src (x : A) := word (a.put x)

def prod : Code (A × B) where
  put x := frame (a.put x.1) (b.put x.2)
  inj := fun _ _ h => Prod.ext (a.inj (frame_inj h).1) (b.inj (frame_inj h).2)
  valid := by
    let l w := (Compare.splitWord w).1
    let r w := (Compare.splitWord w).2
    have pr := Test.same (frame_time Compare.split_time.fst Compare.split_time.snd) (P.arg word)
    refine (pr.and ((a.valid.pull l Compare.split_time.fst).and
      (b.valid.pull r Compare.split_time.snd))).congr ?_
    intro w
    constructor
    · rintro ⟨eq,⟨x,hx⟩,⟨y,hy⟩⟩
      exact ⟨(x,y),by dsimp only; rw [hx,hy]; exact eq⟩
    · rintro ⟨⟨x,y⟩,rfl⟩
      exact ⟨by simp [Compare.split_frame],
        ⟨x,by simp [l,Compare.split_frame]⟩,⟨y,by simp [r,Compare.split_frame]⟩⟩

theorem pair_time : P (a.prod b).src (fun x => D.pair (a.src x.1) (b.src x.2)) :=
  unframe.pull (fun x : A × B => (a.put x.1,b.put x.2)) (P.arg _)

noncomputable def total {M : Type} (bad : M) (f : A → M) (w : Bits) : M :=
  if h : ∃ x, a.put x = w then f (Classical.choose h) else bad

theorem on_put {M : Type} (bad : M) (f : A → M) (x : A) :
    a.total bad f (a.put x) = f x := by
  have h : ∃ y, a.put y = a.put x := ⟨x,rfl⟩
  rw [total,dite_eq_left h,a.inj (Classical.choose_spec h)]

theorem invalid {M : Type} (bad : M) (f : A → M) {w : Bits}
    (no : ¬ ∃ x, a.put x = w) : a.total bad f w = bad := by
  rw [total,dite_eq_right no]

def any : Code Bits := ⟨id,fun _ _ h => h, by
  apply Test.of_bool (b := fun _ => true) (P.const word (.bit true))
  exact fun x => ⟨fun _ => ⟨x,rfl⟩, fun _ => rfl⟩⟩

open Reduction

theorem printed_inj : Function.Injective printed := by
  rintro ⟨n,hn,r⟩ ⟨m,hm,s⟩ h
  have rows := congrArg Binary.parse h
  simp only [printed,Binary.parse_encode,Option.some.injEq] at rows
  have nm : n = m := (tableEntries_length _).symm.trans
    ((congrArg List.length rows).trans (tableEntries_length _))
  subst m
  have e : r = s := by
    apply Lift.Perm.ext
    intro i
    apply Fin.ext
    have eq := congrArg (fun l : List Nat => l[i.val]?) rows
    simpa [tableEntries,List.getElem?_ofFn,i.isLt] using eq
  rw [e]

def table : Code Target :=
  ⟨printed,printed_inj,Test.of_bool Compare.canonical_time Compare.canonical_iff⟩

end Code

theorem empty_size {Z : Type} (h : Z → False) : Size Z 0 :=
  ⟨⟨[],by simp,fun x => (h x).elim⟩,rfl⟩

#print axioms Test.image
#print axioms Code.table
end Count.Profile.Member
