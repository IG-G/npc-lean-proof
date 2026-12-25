import CountComplete

/-!
Decode pairs on all binary inputs. A frame ends with a zero and as
many ones as there are bits in the first component. Re-encoding
distinguishes malformed inputs, for which the decoder returns ([],[]).
-/
namespace Count.Compare
open TreeTime TapeBridge

private def candidate (w : Bits) : Bits × Bits :=
  let r := w.reverse
  let n := r.idxOf false
  let t := (r.drop n).tail
  (t.take n,(t.drop n).reverse)

def splitWord (w : Bits) : Bits × Bits :=
  let v := candidate w
  if frame v.1 v.2 = w then v else ([],[])

private theorem delimiter (n : Nat) (l : Bits) :
    (List.replicate n true ++ (false :: l)).idxOf false = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,List.idxOf_cons,ih]
    rfl

theorem split_frame (a b : Bits) : splitWord (frame a b) = (a,b) := by
  have h : candidate (frame a b) = (a,b) := by
    simp [candidate,frame,List.append_assoc,delimiter]
  simp [splitWord,h]

theorem split_sound (w : Bits) (h : (splitWord w).1 ≠ []) :
    frame (splitWord w).1 (splitWord w).2 = w := by
  dsimp only [splitWord] at *
  split at h
  · next eq => rw [ite_eq_left eq]; exact eq
  · exact False.elim (h rfl)

-- Interpret each tree item as a bit, also on arbitrary outputs of
-- an unframing program whose specification applies only to frames.
private def read (d : D) : Bits := d.items.map (fun i => decide (i = D.bit true))

private theorem read_word (w : Bits) : read (word w) = w := by
  simp only [read,word,D.items_list,List.map_map]
  have e : (fun i => decide (i = D.bit true)) ∘ D.bit = id := by
    funext b
    cases b <;> rfl
  rw [e,List.map_id]

private theorem read_time {f : Bits → D} (h : P word f) :
    P word (fun w => word (read (f w))) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.map p (.eq (.snd .arg) (.pair .nil .nil)),fun w => by
    rw [Prog.eval,hp]
    simp only [word,read,List.map_map]
    rfl⟩

theorem split_time : P word (fun w => D.pair (word (splitWord w).1) (word (splitWord w).2)) := by
  obtain ⟨p,hp⟩ := Count.unframe
  let v (w : Bits) := (read (p.eval (word w)).fst,read (p.eval (word w)).snd)
  have hit (a b : Bits) : v (frame a b) = (a,b) := by
    have eq : p.eval (word (frame a b)) = .pair (word a) (word b) := hp (a,b)
    simp only [v,eq,D.fst,D.snd,read_word]
  have run : P word (fun w => p.eval (word w)) := ⟨p,fun _ => rfl⟩
  have first : P word (fun w => word (v w).1) := read_time run.fst
  have last : P word (fun w => word (v w).2) := read_time run.snd
  have valid := (frame_time first last).eq (P.arg word)
  refine (valid.cond (first.pair last) (P.const word (.pair (word []) (word [])))).cast ?_
  intro w
  by_cases h : ∃ a b, w = frame a b
  · obtain ⟨a,b,rfl⟩ := h
    simp [hit,split_frame]
  · have ne (a b : Bits) : frame a b ≠ w := fun e => h ⟨a,b,e.symm⟩
    have diff (a b : Bits) : word (frame a b) ≠ word w := by
      intro e
      exact ne a b (by simpa only [read_word] using congrArg read e)
    simp [splitWord,ne,diff]

#print axioms split_frame
#print axioms split_time
end Count.Compare
