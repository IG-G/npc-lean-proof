import Uniform
import Sides

/-!
Unary lengths, finite indices and explicit tables. The range program starts
from the empty list. Each step prepends zero and increments every earlier
entry. A square array of unary numbers bounds all intermediate states.
-/
namespace TreeTime

namespace D
def num (n : Nat) := list (List.replicate n nil)

@[simp] theorem num_zero : num 0 = nil := rfl
@[simp] theorem num_succ (n : Nat) : num (n+1) = pair nil (num n) := by
  simp [num,List.replicate_succ]

@[simp] theorem num_size (n : Nat) : (num n).size = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num_succ,size,ih]; simp only [size]; omega

theorem num_inj : Function.Injective num := by
  intro i j e
  have h := congrArg size e
  rw [num_size,num_size] at h
  omega

end D

def Key.nats : Key Nat := ⟨D.num,D.num_inj⟩
def Key.fin (n : Nat) : Key (Fin n) :=
  ⟨fun i => D.num i.val,fun _ _ h => Fin.ext (D.num_inj h)⟩
def D.table (c : List Nat) : D := Key.nats.pack c

namespace P
variable {X : Type} {e : X → D} {n i : X → Nat} {xs : X → List D}

theorem num (k : Nat) : P e (fun _ => D.num k) := P.const e _

theorem length (h : P e (fun x => D.list (xs x))) :
    P e (fun x => D.num (xs x).length) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.map p .nil,fun x => by simp [hp,D.num,List.map_const']⟩

theorem succ (h : P e (fun x => D.num (n x))) :
    P e (fun x => D.num (n x + 1)) :=
  ((const e .nil).pair h).cast (fun _ => (D.num_succ _).symm)

theorem pred (h : P e (fun x => D.num (n x))) :
    P e (fun x => D.num (n x - 1)) :=
  h.snd.cast (fun x => by cases n x <;> simp)

theorem isZero (h : P e (fun x => D.num (n x))) :
    P e (fun x => D.bit (decide (n x = 0))) :=
  (h.eq (const e .nil)).cast (fun x => by cases n x <;> simp)

private theorem read_aux (l : List D) (cap : D) (bound : (D.list l).size ≤ cap.size)
    (j : Nat) (lt : j < l.length) :
    ((List.replicate j D.nil).foldl (fun (s : D) _ => D.clip cap s.snd) (D.list l)).fst =
      l[j] := by
  induction j generalizing l with
  | zero => cases l with
    | nil => contradiction
    | cons => rfl
  | succ j ih =>
    cases l with
    | nil => contradiction
    | cons a t =>
      simp only [D.list,D.size] at bound
      have h : (D.list t).size ≤ cap.size := by omega
      rw [List.replicate_succ,List.foldl_cons,D.list,D.snd,D.clip_eq h]
      exact ih t h (Nat.lt_of_succ_lt_succ lt)

theorem read (h : P e (fun x => D.list (xs x))) (hi : P e (fun x => D.num (i x)))
    (lt : ∀ x, i x < (xs x).length) :
    P e (fun x => (xs x)[i x]'(lt x)) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := hi
  refine ⟨.fst (.fold q p p (.snd (.snd (.snd .arg)))),fun x => ?_⟩
  simp only [Prog.eval,hp,hq,D.num,D.items_list,D.snd]
  exact read_aux _ _ (Nat.le_refl _) (i x) (lt x)

private theorem fits (l : List Nat) (k m : Nat) (len : l.length ≤ k)
    (small : ∀ i ∈ l, i ≤ m) :
    (D.list (l.map D.num)).size ≤ (D.list (List.replicate k (D.num m))).size := by
  induction k generalizing l with
  | zero => simp_all
  | succ k ih =>
    rw [List.replicate_succ,D.list,D.size]
    cases l with
    | nil => simp
    | cons a l =>
      have al := small a (by simp)
      have t := ih l (Nat.le_of_succ_le_succ len)
        (fun i hi => small i (List.mem_cons_of_mem _ hi))
      simp only [List.map_cons,D.list,D.size,D.num_size]
      omega

private def limit (n : Nat) := D.list (List.replicate n (D.num n))
private def increase (s : D) := D.pair .nil (D.list (s.items.map (fun d => .pair .nil d)))

private theorem range_aux (j k : Nat) (le : j ≤ k) :
    (List.replicate j D.nil).foldl (fun s _ => D.clip (limit k) (increase s)) D.nil =
      D.list ((List.range j).map D.num) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ',List.foldl_append,ih (by omega),List.foldl_cons,List.foldl_nil]
    have step : increase (D.list ((List.range j).map D.num)) =
        D.list ((List.range (j+1)).map D.num) := by
      simp [increase,List.range_succ_eq_map,List.map_map,Function.comp_def]
    rw [step]
    exact D.clip_eq (fits _ _ _ (by simpa) (fun i hi => Nat.le_trans
      (Nat.le_of_lt (List.mem_range.mp hi)) le))

theorem range (h : P e (fun x => D.num (n x))) :
    P e (fun x => (Key.fin (n x)).pack (Lift.Cover.fin (n x)).xs) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.fold p .nil (.comp (.map .arg (.fst .arg)) p)
    (.pair .nil (.map (.snd (.snd .arg)) (.pair .nil (.snd .arg)))), fun x => ?_⟩
  simp only [Prog.eval,hp,D.num,D.items_list,D.fst,D.snd,List.map_const',List.length_replicate]
  refine Eq.trans (range_aux (n x) (n x) (Nat.le_refl _)) ?_
  unfold Key.pack
  apply congrArg D.list
  apply List.ext_getElem (by simp [Lift.Cover.fin])
  intro j hj hk
  simp only [List.getElem_map,List.getElem_range,Lift.Cover.fin,List.getElem_ofFn]
  rfl

#print axioms length
#print axioms range
#print axioms read
end P
end TreeTime
