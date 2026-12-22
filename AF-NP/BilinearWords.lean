import BilinearWalk

/-! Row, positivity, and total-length checks for the finite pattern table.
Checking the words with the unextended lengths suffices because every
jump depends on the preceding length only modulo three. -/
namespace Bilinear

private def markers : List I := List.ofFn id

private def columns (p : Pat) : List I :=
  ((markers.map fun i => p.rows[i.val]?.getD []).flatten).map (Fin.ofNat 8)

private def validPattern (p : Pat) : Bool :=
  decide (∀ i : I, 0 < p.r[i.val]?.getD 0 ∧ p.r[i.val]?.getD 0 ≤ 3) &&
  decide (∀ i j : I, p.ret i = p.ret j → i = j) &&
  decide (∀ i : I, rowOK p.ret (p.seg (fun _ => 0)) (nextM i) (mate i) 0
            (p.rows[i.val]?.getD []) = true) &&
  decide (∀ i : I, (columns p).count i = (markers ++ markers ++ markers).count i)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem wordChecks : table.all validPattern = true := by decide +kernel

variable {p : Pat}

private theorem fromChecks (hp : p ∈ table) :
    (((∀ i : I, 0 < p.r[i.val]?.getD 0 ∧ p.r[i.val]?.getD 0 ≤ 3) ∧
      Function.Injective p.ret) ∧ Rows p (fun _ => 0)) ∧
    (columns p).Perm (markers ++ markers ++ markers) := by
  have h := List.all_eq_true.mp wordChecks _ hp
  simp only [validPattern,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨⟨⟨h.1.1.1,fun {_ _} => h.1.1.2 _ _⟩,h.1.2⟩,List.perm_iff_count.mpr h.2⟩

theorem pat_codes (hp : p ∈ table) (i : I) :
    0 < p.r[i.val]?.getD 0 ∧ p.r[i.val]?.getD 0 ≤ 3 :=
  (fromChecks hp).1.1.1 i

theorem ret_inj (hp : p ∈ table) : Function.Injective p.ret :=
  (fromChecks hp).1.1.2

theorem seg_pos (hp : p ∈ table) (q : Vec) (i : I) : 0 < p.seg q i :=
  Nat.lt_of_lt_of_le (pat_codes hp i).1 (Nat.le_add_right _ _)

private theorem rowOK_extend (q : Vec) (z : I) (w : List Nat) (i : I) (b : Fin 3) :
    rowOK p.ret (p.seg q) z i b w =
    rowOK p.ret (p.seg (fun _ => 0)) z i b w := by
  induction w generalizing i b with
  | nil => rfl
  | cons j w ih =>
    have eq : Fin.ofNat 3 (p.seg q i) = Fin.ofNat 3 (p.seg (fun _ => 0) i) := by
      apply Fin.ext
      simp only [Fin.val_ofNat, Pat.seg, Nat.add_mul_mod_self_left]
    simp only [rowOK, eq, ih]

theorem rows_of_mem (hp : p ∈ table) (q : Vec) : Rows p q := by
  intro i
  rw [rowOK_extend]
  exact (fromChecks hp).1.2 i

private theorem map_sum_perm (d : Vec) {l r : List I} (h : l.Perm r) :
    (l.map d).sum = (r.map d).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem join_cost (d : Vec) (l : List I) :
    (((l.map fun i => p.rows[i.val]?.getD []).flatten.map (Fin.ofNat 8)).map d).sum =
      (l.map fun i => cost d (p.rows[i.val]?.getD [])).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.flatten_cons,List.map_append,List.sum_append,
      List.sum_cons,ih]
    simp only [cost,List.map_map,Function.comp_def]

private theorem triple (e : Vec) (l : List I) :
    (l.map fun i => 3 * e i).sum = 3 * (l.map e).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem seg_sum (hp : p ∈ table) {q e : Vec} (hf : Fits p q e) :
    (List.ofFn (p.seg q)).sum = (List.ofFn e).sum := by
  have eq := map_sum_perm (p.seg q) (fromChecks hp).2
  unfold columns at eq
  rw [join_cost] at eq
  unfold Fits at hf
  simp only [hf,List.map_append,List.sum_append] at eq
  rw [triple] at eq
  simp only [markers,List.map_ofFn,Function.comp_id] at eq
  omega

#print axioms rows_of_mem
#print axioms ret_inj
#print axioms pat_codes
#print axioms seg_pos
#print axioms seg_sum
end Bilinear
