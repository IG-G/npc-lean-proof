import CountFrame
import TapeCompleteness

/-! Pairing and unpairing binary inputs in the uniform program model. -/
namespace Count
open TreeTime TapeBridge
variable {X : Type} {e : X → D} {a b : X → Nat}

theorem plus (h : P e (fun x => D.num (a x))) (k : P e (fun x => D.num (b x))) :
    P e (fun x => D.num (a x + b x)) := by
  unfold D.num at *
  exact (h.append k).cast (fun _ => by rw [List.replicate_append_replicate])

theorem times (h : P e (fun x => D.num (a x))) (k : P e (fun x => D.num (b x))) :
    P e (fun x => D.num (a x * b x)) := by
  let m (x) := List.replicate (b x) D.nil
  have eq (n : Nat) (x : X) :
      (List.replicate n (m x)).flatten = List.replicate (n*b x) D.nil := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm]
      exact List.replicate_append_replicate
  let l (x) := List.replicate (a x) D.nil
  have rows := P.map l (fun _ => id) (fun x _ => D.list (m x))
    (h.cast (fun x => by simp [l,D.num])) (fun r _ _ hr _ => k.pull r hr)
  have out := P.flatten (l := fun x => (l x).map (fun _ => m x))
    (e := e) (by simp only [List.map_map]; exact rows)
  exact out.cast (fun x => by simp only [l,List.map_replicate,eq,D.num])

theorem polyTime (p : Poly) (h : P e (fun x => D.num (a x))) :
    P e (fun x => D.num (p.val (a x))) := by
  induction p with
  | X => exact h
  | lit n => exact P.const e (D.num n)
  | add _ _ p q => exact plus p q
  | mul _ _ p q => exact times p q

private theorem dropped (n : Nat) (l : List D) (cap : D)
    (bound : (D.list l).size ≤ cap.size) :
    (List.replicate n D.nil).foldl (fun s _ => D.clip cap s.snd) (D.list l) =
      D.list (l.drop n) := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    cases l with
    | nil =>
      rw [D.list,D.snd,D.clip_eq (show D.nil.size ≤ cap.size from bound)]
      simpa only [D.list,List.drop_nil] using ih [] bound
    | cons i l =>
      have le : (D.list l).size ≤ cap.size := by simp only [D.list,D.size] at bound; omega
      rw [D.list,D.snd,D.clip_eq le]
      exact ih l le

theorem dropTime {l : X → List D} (h : P e (fun x => D.list (l x)))
    (k : P e (fun x => D.num (a x))) :
    P e (fun x => D.list ((l x).drop (a x))) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨.fold q p p (.snd (.snd (.snd .arg))), fun x => ?_⟩
  simp only [Prog.eval,hp,hq,D.num,D.items_list,D.snd]
  exact dropped _ _ _ (Nat.le_refl _)

theorem frame_time {w z : X → Bits} (hw : P e (fun x => word (w x)))
    (hz : P e (fun x => word (z x))) : P e (fun x => word (frame (w x) (z x))) := by
  have n := CircuitTime.wordLength.pull w hw
  have tail := P.map (fun x => List.replicate (w x).length D.nil) (fun _ => id)
    (fun _ _ => D.bit true) (n.cast (fun x => by simp [D.num]))
    (fun _ u _ _ _ => P.const u (D.bit true))
  unfold word at *
  have last : P e (fun x => D.list (.bit false :: (List.replicate (w x).length D.nil).map
      (fun _ => D.bit true))) := (P.const e (D.bit false)).pair tail
  refine (hz.append (hw.reverse.append last)).cast ?_
  intro x
  simp only [frame,List.map_append,List.map_reverse,List.map_cons,List.map_replicate]

private theorem firstZero (n : Nat) (l : List D) :
    (List.replicate n (D.bit true) ++ (D.bit false :: l)).idxOf (D.bit false) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,List.idxOf_cons,ih]
    rfl

theorem unframe : P (fun x : Bits × Bits => word (frame x.1 x.2))
    (fun x => D.pair (word x.1) (word x.2)) := by
  let src (x : Bits × Bits) := word (frame x.1 x.2)
  let data (x : Bits × Bits) := (x.1.map D.bit) ++ (x.2.map D.bit).reverse
  let head (x : Bits × Bits) := List.replicate x.1.length (D.bit true)
  let input (x : Bits × Bits) := head x ++ (D.bit false :: data x)
  have rev : P src (fun x => D.list (input x)) := by
    refine (P.reverse (xs := fun x => (frame x.1 x.2).map D.bit) (P.arg src)).cast ?_
    intro x
    simp [input,data,head,frame]
  have n : P src (fun x => D.num x.1.length) :=
    (rev.idxOf (P.const src (D.bit false))).cast (fun x => by dsimp only [input,head]; rw [firstZero])
  have tail : P src (fun x => D.list (data x)) := by
    refine (dropTime rev n).snd.cast ?_
    intro x
    unfold input
    rw [List.drop_left' (show (head x).length = x.1.length from List.length_replicate)]
    rfl
  have z : P src (fun x => word x.2) := by
    refine (dropTime tail n).reverse.cast ?_
    intro x
    unfold data
    rw [List.drop_left' (List.length_map _),List.reverse_reverse]
    rfl
  refine P.pair ?_ z
  have len := CircuitTime.wordLength.pull Prod.snd z
  refine (dropTime tail.reverse len).reverse.cast ?_
  intro x
  unfold data
  rw [List.reverse_append,List.reverse_reverse,List.drop_left' (List.length_map _),
    List.reverse_reverse]
  rfl

#print axioms frame_time
#print axioms unframe
end Count
