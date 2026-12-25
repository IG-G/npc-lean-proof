import GraphInput

/-! Names of the free ends, with separate tags for products, copies
and the two spare ends. The payload retains the directed edge and phase. -/
namespace TreeTime
open GraphSlots FourPositions

def Key.point : Key Point where
  code
    | .A => D.num 0
    | .B => D.num 1
    | .C => D.num 2
    | .D => D.num 3
  inj := by intro i j h; cases i <;> cases j <;> simp at *

def Key.slot : Key Slot where
  code
    | .a => D.num 0
    | .b => D.num 1
    | .c => D.num 2
  inj := by intro i j h; cases i <;> cases j <;> simp at *

namespace Graph
def directed (a : Graph) := a.edge.prod Key.bits
def copy (a : Graph) := a.occ.prod Key.bits
def port (a : Graph) : Key (Port a.E) where
  code
    | .prod d j i => .pair (.num 0) (.pair (.pair (a.directed d) (.bit j)) (Key.point i))
    | .dup k j i => .pair (.num 1) (.pair (.pair (a.copy k) (.bit j)) (Key.point i))
    | .spare b => .pair (.num 2) (.bit b)
  inj := by
    intro i j h
    cases i <;> cases j <;> simp at h
    · rw [a.directed.inj h.1.1, Key.bits.inj h.1.2, Key.point.inj h.2]
    · rw [a.copy.inj h.1.1, Key.bits.inj h.1.2, Key.point.inj h.2]
    · exact congrArg Port.spare (Key.bits.inj h)

end Graph
end TreeTime
