import PathTime

/-! A site and its part carry the same tag. The site key retains
the point and slot where applicable. A middle site's proof that its
string is long has no effect on the key. -/
namespace TreeTime
open GraphSlots
namespace Graph

def partKey (a : Graph) : Key (Part a.E) where
  code
    | .prod d => .pair (.num 0) (a.directed d)
    | .dup k => .pair (.num 1) (a.copy k)
    | .es d => .pair (.num 2) (a.directed d)
    | .cs k => .pair (.num 3) (a.copy k)
    | .spare => .pair (.num 4) .nil
    | .first p => .pair (.num 5) (a.port p)
    | .middle p => .pair (.num 6) (a.port p)
    | .last p => .pair (.num 7) (a.port p)
  inj := by
    intro i j h
    cases i <;> cases j <;> simp only [D.pair.injEq, D.num_inj.eq_iff] at h
    all_goals first | rfl | (exact absurd h.1 (by decide)) |
      (rw [a.directed.inj h.2]) | (rw [a.copy.inj h.2]) | (rw [a.port.inj h.2])

def site (a : Graph) (s : Port a.E → Bool) : Key (Site s) where
  code
    | .prod d q i => .pair (.num 0) (.pair (.pair (a.directed d) (Key.point q)) (Key.point i))
    | .dup k q i => .pair (.num 1) (.pair (.pair (a.copy k) (Key.slot q)) (Key.point i))
    | .es d i => .pair (.num 2) (.pair (a.directed d) (Key.point i))
    | .cs k i => .pair (.num 3) (.pair (a.copy k) (Key.point i))
    | .spare b => .pair (.num 4) (.bit b)
    | .first p => .pair (.num 5) (a.port p)
    | .middle p _ => .pair (.num 6) (a.port p)
    | .last p => .pair (.num 7) (a.port p)
  inj := by
    intro i j h
    cases i <;> cases j <;> simp only [D.pair.injEq, D.num_inj.eq_iff] at h
    all_goals try exact absurd h.1 (by decide)
    · rw [a.directed.inj h.2.1.1, Key.point.inj h.2.1.2, Key.point.inj h.2.2]
    · rw [a.copy.inj h.2.1.1, Key.slot.inj h.2.1.2, Key.point.inj h.2.2]
    · rw [a.directed.inj h.2.1, Key.point.inj h.2.2]
    · rw [a.copy.inj h.2.1, Key.point.inj h.2.2]
    · rw [Key.bits.inj h.2]
    · rw [a.port.inj h.2]
    · cases a.port.inj h.2; rfl
    · rw [a.port.inj h.2]

end Graph
end TreeTime
