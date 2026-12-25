import BitComplexity

/-!
The bit-string and tree formulations of a reduction agree on arbitrary
word languages. In the reverse implication the program may emit any tree.
The final conversion, including early termination at an invalid item, is
itself computable by a uniform program.
-/
namespace TreeTime
open BitRun

private def keep : Prog :=
  let i := Prog.fst (.snd .arg)
  let add := Prog.pair i (.snd (.snd .arg))
  .branch (.eq i .nil) add (.branch (.eq i (.pair .nil .nil)) add .nil)

private def normalize : Prog :=
  let rev := Prog.fold .arg .nil .arg (.pair (.fst (.snd .arg)) (.snd (.snd .arg)))
  .fold rev .nil .arg keep

private theorem readItem (i xs : D) :
    word (unpackWord (D.pair i xs).bits) =
      keep.eval (.pair .nil (.pair i (word (unpackWord xs.bits)))) := by
  cases i with
  | nil => rfl
  | pair a b =>
    cases a <;> cases b <;> simp [keep,Prog.eval,D.bits,unpackWord,word,D.bit]

private theorem shorter (xs : D) :
    (word (unpackWord xs.bits)).size ≤ xs.size := by
  induction xs with
  | nil => exact Nat.le_refl _
  | pair i xs _ ih =>
    rw [readItem]
    let good := D.pair i (word (unpackWord xs.bits))
    change (if D.bit (decide (i = D.nil)) = D.bit true then good else
      if D.bit (decide (i = D.pair .nil .nil)) = D.bit true then good
      else D.nil).size ≤ i.size + xs.size + 1
    have le : good.size ≤ i.size + xs.size + 1 := by unfold good; rw [D.size]; omega
    split
    · exact le
    · split
      · exact le
      · rw [D.size]; omega

private theorem decodeFold (cap : D) (l : List D) (h : (D.list l).size ≤ cap.size) :
    l.reverse.foldl (fun s i => D.clip cap (keep.eval (.pair cap (.pair i s)))) .nil =
      word (unpackWord (D.list l).bits) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,List.foldl_append,ih (by simp only [D.list,D.size] at h; omega)]
    rw [List.foldl_cons,List.foldl_nil,D.list,readItem]
    have le := Nat.le_trans (shorter (.pair i (D.list l))) h
    rw [readItem] at le
    exact D.clip_eq le

private theorem normalize_eval (d : D) :
    normalize.eval d = word (unpackWord d.bits) := by
  have r := D.prepend d d.items [] (by simp)
  simp only [D.list, List.append_nil] at r
  simp only [normalize,Prog.eval,D.fst,D.snd,r,D.items_list]
  simpa only [D.list_items] using decodeFold d d.items (by simp)

theorem translate_uniform (p : Prog) :
    P word (fun w => word (translate p w).1) := by
  refine ⟨.comp normalize p, fun w => ?_⟩
  simp only [translate,packWord_eq,BitRun.value,Prog.eval,normalize_eval]

theorem translate_polynomial (p : Prog) :
    ∃ b : Poly, ∀ w : Bits,
      (translate p w).2 + (translate p w).1.length ≤ b.val w.length := by
  refine ⟨Poly.lit 32 * linear.subst p.bound + Poly.lit 5 * Poly.X + Poly.lit 3, ?_⟩
  intro w
  have h := Nat.le_trans (p.cost_bound (word w)) (p.bound.mono (word_le w))
  have pack := (word_length w).2
  have work := BitRun.work p (word w)
  have length := unpackWord_length (p.eval (word w)).bits
  rw [D.bits_length] at length
  simp only [translate,packWord_eq,BitRun.value,D.bits_length,Poly.val,Poly.val_subst]
  omega

def BitManyOne (L K : Bits → Prop) :=
  ∃ (p : Prog) (b : Poly), ∀ w,
    let r := translate p w
    (L w ↔ K r.1) ∧ r.2 + r.1.length ≤ b.val w.length

theorem bit_many_one_iff (L K : Bits → Prop) :
    BitManyOne L K ↔ ManyOne word L word K := by
  constructor
  · rintro ⟨p,_,h⟩
    exact ⟨fun w => (translate p w).1, translate_uniform p,fun w => (h w).1⟩
  · rintro ⟨f,⟨p,hp⟩,ok⟩
    obtain ⟨b,hb⟩ := translate_polynomial p
    refine ⟨p,b,fun w => ⟨?_,hb w⟩⟩
    simpa only [translate,packWord_eq,BitRun.value,hp,unpackWord_eq] using ok w

theorem np_iff_bit_reduction (L : Bits → Prop) :
    NP word L ↔ BitManyOne L Problem := by
  rw [bit_many_one_iff]
  exact ⟨binary_complete.2 word L,fun h => h.pullback binary_complete.1⟩

#print axioms translate_uniform
#print axioms translate_polynomial
#print axioms bit_many_one_iff
#print axioms np_iff_bit_reduction
end TreeTime
