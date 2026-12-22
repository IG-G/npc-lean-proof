import BilinearCheck

/-! The two tables of the finite enumeration use disjoint five-bit slots.
An update may flip several bits, all within a single slot. -/
namespace Bilinear.Check

private theorem slot (m i : Nat) : get m i = (m >>> (5*i)) % 2^5 :=
  Nat.and_two_pow_sub_one_eq_mod _ 5

theorem limit (m i : Nat) : get m i < 32 := by
  rw [slot]
  exact Nat.mod_lt _ (by decide)

private theorem test (m i b : Nat) :
    (get m i).testBit b = (decide (b < 5) && m.testBit (5*i+b)) := by
  rw [slot,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

private theorem above {x b : Nat} (hx : x < 32) (hb : 5 ≤ b) :
    x.testBit b = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n:=2) (by decide) hb))

theorem get_put (m i j x : Nat) (hx : x < 32) :
    get (put m i x) j = if j = i then x else get m j := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases same : j = i
  · subst j
    rw [ite_eq_left rfl, test]
    by_cases small : b < 5
    · simp only [put,Nat.testBit_xor,Nat.testBit_shiftLeft,test,
        Nat.le_add_right,decide_true,Bool.true_and,Nat.add_sub_cancel_left,
        small,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    · simp only [small,decide_false,Bool.false_and,above hx (by omega : 5 ≤ b)]
  rw [ite_eq_right same, test, test]
  by_cases small : b < 5
  · simp only [put,Nat.testBit_xor,Nat.testBit_shiftLeft,small,decide_true,Bool.true_and]
    by_cases lt : 5*j+b ≥ 5*i
    · have large : 5 ≤ 5*j+b-5*i := by omega
      simp only [above hx large,above (limit m i) large,Bool.xor_false,Bool.and_false]
    · simp only [lt,decide_false,Bool.false_and,Bool.xor_false]
  · simp only [small,decide_false,Bool.false_and]

theorem pick_mem (m : Nat) {xs : List Nat} (h : xs ≠ []) : pick m xs ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons i l ih =>
    cases l with
    | nil => simp [pick]
    | cons j l =>
      rw [pick]
      split
      · exact List.mem_cons_of_mem _ (ih (by simp))
      · exact List.mem_cons_self

#print axioms get_put
end Bilinear.Check
