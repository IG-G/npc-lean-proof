import BilinearWire
import BilinearBits

/-! Every contracted link preserves the row end and weakly decreases
the remaining length. A traversed arc decreases it strictly. -/
namespace Bilinear.Check

theorem join_sound {L : Lab} {m i j : Nat} {k : Nat → Bool} (h : Wire L m)
    (hi : i < 32) (hj : j < 32) (edge : Step L i j) (test : join m i j k = true) :
    ∃ n, Wire L n ∧ k n = true := by
  let x := get m i
  let y := get m (32+j)
  have hx : x < 32 := limit _ _
  have hy : y < 32 := limit _ _
  have e : Before (L.dst x) (L.src i) := h.1 i hi
  have f : Before (L.dst j) (L.src y) := h.2 j hj
  have chain : (L.dst x).1 = (L.src y).1 := e.1.trans (edge.1.trans f.1)
  have live : x ≠ j := by
    intro eq
    rw [eq] at e
    exact Nat.not_lt_of_le e.2 edge.2
  have same : 24 ≤ x → 24 ≤ y → x = y := fun a b =>
    (L.entry x a hx).symm.trans (chain.trans (L.terminal y b hy))
  have ok : (x == j || (24 ≤ x && 24 ≤ y && x != y)) = false := by
    by_cases a : 24 ≤ x <;> by_cases b : 24 ≤ y <;> simp [a,b,live, same]
    exact fun eq => live ((same a b).trans eq)
  have link : Before (L.dst x) (L.src y) :=
    ⟨chain, Nat.le_trans f.2 (Nat.le_trans (Nat.le_of_lt edge.2) e.2)⟩
  refine ⟨put (put m y x) (32+x) y, ⟨?_,?_⟩, ?_⟩
  · intro a ha
    rw [get_put _ _ _ _ hy, ite_eq_right (by omega), get_put _ _ _ _ hx]
    split
    · subst a; exact link
    exact h.1 a ha
  · intro a ha
    rw [get_put _ _ _ _ hy]
    by_cases eq : a = x
    · subst a; simp only [ite_true]; exact link
    rw [ite_eq_right (by omega), get_put _ _ _ _ hx, ite_eq_right (by omega)]
    exact h.2 a ha
  · change (if (x == j || (24 ≤ x && 24 ≤ y && x != y)) then true
      else k (put (put m y x) (32+x) y)) = true at test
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

private theorem walk_sound (hs : Function.Injective s) (edges : Edges L s d)
    (n : Nat) (src dst : List Nat) (m w : Nat)
    (len : src.length = n) (nd : src.Nodup)
    (bound : ∀ i ∈ src, i < 8)
    (avail : ∀ i : I, i.val ∈ src → (s i).val ∈ dst)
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
    have mem := pick_mem m nonempty
    let i : I := ⟨pick m src, bound _ mem⟩
    have small : d i % 3 ∈ [0,1,2] := by simp; omega
    rw [walk] at test
    have this := List.all_eq_true.mp (List.all_eq_true.mp test _ (avail i mem)) _ small
    obtain ⟨m',h',test'⟩ := glue_sound edges h i this
    apply ih (src.erase i.val) (dst.erase (s i).val) m' (put w i.val (3*(s i).val+d i%3))
      _ _ _ _ _ h' test'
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
    · intro a ha
      rw [get_put _ _ _ _ (by omega)]
      by_cases eq : a.val = i.val
      · rw [ite_eq_left eq, show a = i from Fin.ext eq]
      rw [ite_eq_right eq]
      exact record a (fun h => ha ((List.mem_erase_of_ne eq).mpr h))

theorem packed (hs : Function.Injective s) (h : Wire L start)
    (edges : Edges L s d) (test : verified = true) :
    ∃ z, (∀ i : I, get z i.val = 3*(s i).val+d i%3) ∧ ok z = true := by
  apply walk_sound hs edges 8 (List.range 8) (List.range 8) start 0
    (by simp) List.nodup_range _ _ _ h test
  · exact fun _ ha => List.mem_range.mp ha
  · exact fun a _ => List.mem_range.mpr (s a).isLt
  · exact fun a ha => False.elim (ha (List.mem_range.mpr a.isLt))

#print axioms packed
end Bilinear.Check
