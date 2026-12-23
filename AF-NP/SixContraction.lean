import SixCheck
import SixWire
import SixBits

/-! Every contracted link preserves the row end and weakly decreases
the remaining length. A traversed arc decreases it strictly. -/
namespace Six.Check

theorem join_sound {L : Lab} {m i j : Nat} {k : Nat → Bool} (h : Wire L m)
    (hi : i < 48) (hj : j < 48) (edge : Step L i j) (test : join m i j k = true) :
    ∃ n, Wire L n ∧ k n = true := by
  let x := get m i
  let y := get m (48+j)
  have hx : x < 48 := (h.1 i hi).1
  have hy : y < 48 := (h.2 j hj).1
  have e : Before (L.dst x) (L.src i) := (h.1 i hi).2
  have f : Before (L.dst j) (L.src y) := (h.2 j hj).2
  have chain : (L.dst x).1 = (L.src y).1 := e.1.trans (edge.1.trans f.1)
  have live : x ≠ j := by
    intro eq
    rw [eq] at e
    exact Nat.not_lt_of_le e.2 edge.2
  have same : 36 ≤ x → 36 ≤ y → x = y := fun a b =>
    (L.entry x a hx).symm.trans (chain.trans (L.terminal y b hy))
  have ok : (x == j || (36 ≤ x && 36 ≤ y && x != y)) = false := by
    by_cases a : 36 ≤ x <;> by_cases b : 36 ≤ y <;> simp [a,b,live, same]
    exact fun eq => live ((same a b).trans eq)
  have link : Before (L.dst x) (L.src y) :=
    ⟨chain, Nat.le_trans f.2 (Nat.le_trans (Nat.le_of_lt edge.2) e.2)⟩
  refine ⟨put (put m y x) (48+x) y, ⟨?_,?_⟩, ?_⟩
  · intro a ha
    rw [get_put _ _ _ _ (by omega : y < 64), ite_eq_right (by omega), get_put _ _ _ _ (by omega : x < 64)]
    split
    · subst a; exact ⟨hx,link⟩
    exact h.1 a ha
  · intro a ha
    rw [get_put _ _ _ _ (by omega : y < 64)]
    by_cases eq : a = x
    · subst a; simp only [ite_true]; exact ⟨hy,link⟩
    rw [ite_eq_right (by omega), get_put _ _ _ _ (by omega : x < 64), ite_eq_right (by omega)]
    exact h.2 a ha
  · change (if (x == j || (36 ≤ x && 36 ≤ y && x != y)) then true
      else k (put (put m y x) (48+x) y)) = true at test
    rw [ok] at test
    exact test

variable {L : Lab} {s : I → I} {d : Vec}

theorem glue_sound {m : Nat} {k : Nat → Bool} (edges : Edges L s d)
    (h : Wire L m) (i : I)
    (test : glue m i.val (s i).val (d i % 3) k = true) :
    ∃ n, Wire L n ∧ k n = true := by
  have a := edges i 0
  have b := edges i 1
  have c := edges i 2
  change Step L (3*i.val+0) (3*(s i).val+(0+d i)%3) at a
  change Step L (3*i.val+1) (3*(s i).val+(1+d i)%3) at b
  change Step L (3*i.val+2) (3*(s i).val+(2+d i)%3) at c
  rw [Nat.zero_add] at a
  rw [show (1+d i)%3=(d i%3+1)%3 by omega] at b
  rw [show (2+d i)%3=(d i%3+2)%3 by omega] at c
  unfold glue at test
  obtain ⟨m₁,h₁,t₁⟩ := join_sound h (by omega) (by omega) a test
  obtain ⟨m₂,h₂,t₂⟩ := join_sound h₁ (by omega) (by omega) b t₁
  exact join_sound h₂ (by omega) (by omega) c t₂


private theorem pick_mem (m b : Nat) {xs : List Nat} (h : xs ≠ []) : pick m b xs ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons i l ih =>
    cases l with
    | nil => simp [pick]
    | cons j l =>
      rw [pick]
      cases Nat.ble (priority m b (pick m b (j::l))) (priority m b i)
      · exact List.mem_cons_of_mem _ (ih (by simp))
      · exact List.mem_cons_self

private theorem each_sound {k : Nat → Bool} {a x y : Nat} {xs : List Nat}
    (mem : y ∈ xs) (eq : 36 ≤ a → x = y) (test : each xs a x k = true) :
    k y = true := by
  unfold each at test
  split at test
  · next ha => simpa [eq ha,mem] using test
  exact List.all_eq_true.mp test y mem

private theorem forward {m : Nat} (h : Wire L m) (base : Wire L start)
    (edges : Edges L s d) (i : I) :
    let x := get m (3*i.val+(3-d i%3)%3)
    36 ≤ x → x-36 = (s i).val := by
  let b : Fin 3 := ⟨(3-d i%3)%3,by omega⟩
  have a := (edges i b).1
  rw [show (b.val+d i)%3 = 0 by dsimp [b]; omega, Nat.add_zero] at a
  have eq : ∀ j : I, get start (48+3*j.val) = 36+j.val := by decide +kernel
  obtain ⟨_,f⟩ := base.2 (3*(s i).val) (by omega)
  rw [eq] at f
  obtain ⟨hx,e⟩ := h.1 (3*i.val+b.val) (by omega)
  intro x known
  have same : x = 36+(s i).val :=
    (L.entry x known hx).symm.trans (e.1.trans
      (a.trans (f.1.trans (L.terminal _ (by omega) (by omega)))))
  omega

private theorem backward {m : Nat} (h : Wire L m) (base : Wire L start)
    (edges : Edges L s d) (i : I) :
    let y := get m (48+(3*(s i).val+d i%3))
    36 ≤ y → get start (48+y) / 3 = i.val := by
  have a := (edges i 0).1
  change (L.src (3*i.val)).1 = (L.dst (3*(s i).val+(0+d i)%3)).1 at a
  rw [Nat.zero_add] at a
  have eq : ∀ j : I, 36 ≤ get start (3*j.val) ∧
      get start (48+get start (3*j.val)) / 3 = j.val := by decide +kernel
  obtain ⟨hx,e⟩ := base.1 (3*i.val) (by omega)
  obtain ⟨hy,f⟩ := h.2 (3*(s i).val+d i%3) (by omega)
  intro y known
  have same : get start (3*i.val) = y :=
    (L.entry _ (eq i).1 hx).symm.trans (e.1.trans
      (a.trans (f.1.trans (L.terminal y known hy))))
  rw [← same]
  exact (eq i).2

private theorem choices_sound {m : Nat} {src dst : List Nat} {k : Nat → Nat → Nat → Bool}
    (h : Wire L m) (base : Wire L start) (edges : Edges L s d)
    (nonempty : src ≠ []) (bound : ∀ i ∈ src, i < 12)
    (avail : ∀ i : I, i.val ∈ src → (s i).val ∈ dst)
    (back : ∀ j ∈ dst, ∃ i : I, i.val ∈ src ∧ (s i).val = j)
    (test : choices m src dst k = true) :
    ∃ i : I, i.val ∈ src ∧ k i.val (s i).val (d i%3) = true := by
  have mem := pick_mem m 0 nonempty
  have small (i : I) : d i % 3 ∈ [0,1,2] := by simp; omega
  unfold choices at test
  dsimp only at test
  split at test
  · have ne : dst ≠ [] := by
      have ha := avail ⟨pick m 0 src,bound _ mem⟩ mem
      intro nil; simp [nil] at ha
    obtain ⟨i,hi,eq⟩ := back _ (pick_mem m 48 ne)
    rw [← eq] at test
    exact ⟨i,hi,each_sound (k := fun a => k a (s i).val (d i%3)) hi (backward h base edges i)
      (List.all_eq_true.mp test _ (small i))⟩
  let i : I := ⟨pick m 0 src, bound _ mem⟩
  exact ⟨i,mem,each_sound (k := fun b => k i.val b (d i%3)) (avail i mem) (forward h base edges i)
    (List.all_eq_true.mp test _ (small i))⟩

private theorem walk_sound (base : Wire L start) (hs : Function.Injective s) (edges : Edges L s d)
    (n : Nat) (src dst : List Nat) (m w : Nat)
    (ndst : dst.Nodup) (len : src.length = n) (nd : src.Nodup)
    (bound : ∀ i ∈ src, i < 12)
    (avail : ∀ i : I, i.val ∈ src → (s i).val ∈ dst)
    (back : ∀ j ∈ dst, ∃ i : I, i.val ∈ src ∧ (s i).val = j)
    (record : ∀ i : I, i.val ∉ src → get w i.val = 3*(s i).val+d i%3)
    (h : Wire L m) (test : walk n src dst m w = true) :
    ∃ z, (∀ i : I, get z i.val = 3*(s i).val+d i%3) ∧ ok z = true := by
  induction n generalizing src dst m w with
  | zero =>
    have nil := List.length_eq_zero_iff.mp len
    refine ⟨w,fun i => record i (by simp [nil]),?_⟩
    rwa [walk] at test
  | succ n ih =>
    have nonempty : src ≠ [] := by intro nil; simp [nil] at len
    rw [walk] at test
    obtain ⟨i,mem,this⟩ := choices_sound h base edges nonempty bound avail back test
    obtain ⟨m',h',test'⟩ := glue_sound edges h i this
    apply ih (src.erase i.val) (dst.erase (s i).val) m' (put w i.val (3*(s i).val+d i%3))
      (ndst.erase _) _ _ _ _ _ _ h' test'
    · rw [List.length_erase_of_mem mem, len]; omega
    · exact nd.erase _
    · exact fun a ha => bound a (List.mem_of_mem_erase ha)
    · intro a ha
      have neq : (s a).val ≠ (s i).val := by
        intro eq
        obtain rfl := hs (Fin.ext eq)
        exact nd.not_mem_erase ha
      rw [List.mem_erase_of_ne neq]
      exact avail a (List.mem_of_mem_erase ha)
    · intro j hj
      obtain ⟨a,ha,eq⟩ := back _ (List.mem_of_mem_erase hj)
      refine ⟨a,?_,eq⟩
      have neq : a.val ≠ i.val := by
        intro same
        have ai : a = i := Fin.ext same
        rw [ai] at eq
        rw [← eq] at hj
        exact ndst.not_mem_erase hj
      exact (List.mem_erase_of_ne neq).mpr ha
    · intro a ha
      rw [get_put _ _ _ _ (by omega)]
      by_cases eq : a.val = i.val
      · rw [ite_eq_left eq, show a = i from Fin.ext eq]
      rw [ite_eq_right eq]
      exact record a (fun h => ha ((List.mem_erase_of_ne eq).mpr h))

theorem packed (hs : Function.Injective s) (h : Wire L start)
    (edges : Edges L s d) (test : verified = true) :
    ∃ z, (∀ i : I, get z i.val = 3*(s i).val+d i%3) ∧ ok z = true := by
  apply walk_sound h hs edges 12 (List.range 12) (List.range 12) start 0
    List.nodup_range (by simp) List.nodup_range _ _ _ _ h test
  · exact fun _ ha => List.mem_range.mp ha
  · exact fun a _ => List.mem_range.mpr (s a).isLt
  · intro j hj
    obtain ⟨i,hi⟩ := Completion.onto (List.finRange 12) List.mem_finRange hs
      ⟨j,List.mem_range.mp hj⟩
    exact ⟨i,List.mem_range.mpr i.isLt,congrArg Fin.val hi⟩
  · exact fun a ha => False.elim (ha (List.mem_range.mpr a.isLt))

#print axioms packed
end Six.Check
