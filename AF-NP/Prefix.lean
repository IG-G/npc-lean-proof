import TreeCost

/-! Prefix coding of the binary trees used by the evaluator. Every
constructor contributes one bit. Appending an arbitrary suffix preserves
the identity of the leading tree and the boundary of its code. -/
namespace TreeTime
namespace D

def bits : D → List Bool
  | .nil => [false]
  | .pair a b => true :: (a.bits ++ b.bits)

@[simp] theorem bits_length (d : D) : d.bits.length = d.size := by
  induction d <;> simp_all [bits]

theorem bits_unique (d e : D) (x y : List Bool) (eq : d.bits ++ x = e.bits ++ y) :
    d = e ∧ x = y := by
  induction d generalizing e x y with
  | nil => cases e <;> simp_all [bits]
  | pair a b ha hb =>
    cases e with
    | nil => simp [bits] at eq
    | pair c d =>
      simp only [bits,List.cons_append,List.append_assoc,List.cons.injEq] at eq
      obtain ⟨rfl,tail⟩ := ha c (b.bits ++ x) (d.bits ++ y) eq.2
      obtain ⟨rfl,rfl⟩ := hb d x y tail
      exact ⟨rfl,rfl⟩

theorem bits_inj : Function.Injective bits := by
  intro d e eq
  exact (bits_unique d e [] [] (by simpa using eq)).1

theorem bits_prefix {d e : D} : d.bits <+: e.bits ↔ d = e := by
  constructor
  · rintro ⟨x,h⟩
    exact (bits_unique d e x [] (by simpa using h)).1
  · rintro rfl
    exact List.prefix_refl _

#print axioms bits_length
#print axioms bits_unique
#print axioms bits_inj
end D
end TreeTime
