import SixCode

/-! The two tables of the finite enumeration use disjoint six-bit slots.
An update may flip several bits, all within a single slot. -/
namespace Six.Check

private theorem slot (m i : Nat) : get m i = (m >>> (6*i)) % 2^6 :=
  Nat.and_two_pow_sub_one_eq_mod _ 6

theorem limit (m i : Nat) : get m i < 64 := by
  rw [slot]
  exact Nat.mod_lt _ (by decide)

private theorem test (m i b : Nat) :
    (get m i).testBit b = (decide (b < 6) && m.testBit (6*i+b)) := by
  rw [slot,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

private theorem above {x b : Nat} (hx : x < 64) (hb : 6 ≤ b) :
    x.testBit b = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n:=2) (by decide) hb))

theorem get_put (m i j x : Nat) (hx : x < 64) :
    get (put m i x) j = if j = i then x else get m j := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases same : j = i
  · subst j
    rw [ite_eq_left rfl, test]
    by_cases small : b < 6
    · simp only [put,Nat.testBit_xor,Nat.testBit_shiftLeft,test,
        Nat.le_add_right,decide_true,Bool.true_and,Nat.add_sub_cancel_left,
        small,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    · simp only [small,decide_false,Bool.false_and,above hx (by omega : 6 ≤ b)]
  rw [ite_eq_right same, test, test]
  by_cases small : b < 6
  · simp only [put,Nat.testBit_xor,Nat.testBit_shiftLeft,small,decide_true,Bool.true_and]
    by_cases lt : 6*j+b ≥ 6*i
    · have large : 6 ≤ 6*j+b-6*i := by omega
      simp only [above hx large,above (limit m i) large,Bool.xor_false,Bool.and_false]
    · simp only [lt,decide_false,Bool.false_and,Bool.xor_false]
  · simp only [small,decide_false,Bool.false_and]


private theorem extract (xs : List I) (p : Pat) (i : I) (h : i ∈ xs) :
    get (xs.foldr (fun j acc => put acc j.val (label p j)) 0) i.val = label p i := by
  induction xs with
  | nil => simp at h
  | cons j l ih =>
    simp only [List.foldr_cons]
    rw [get_put _ _ _ _ (by unfold label; omega)]
    by_cases same : i = j
    · subst j; simp
    rw [ite_eq_right (fun e => same (Fin.ext e))]
    exact ih ((List.mem_cons.mp h).resolve_left same)

theorem roundtrip (p : Pat) (i : I) :
    get (key p) i.val = 3*(p.ret i).val+(p.r[i.val]?.getD 0)%3 := by
  apply extract
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

#print axioms get_put
#print axioms roundtrip
end Six.Check
