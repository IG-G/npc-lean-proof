import ChartInput
import CoverTime
namespace TreeTime
open GraphSlots
structure Graph where
  E : Type
  V : Type
  edge : Key E
  vert : Key V
  l : Lift.Cover E
  g : E → Bool → V

namespace Graph
def occ (a : Graph) := (a.edge.prod Key.bits).prod Key.bits
def os (a : Graph) := occCover a.l
def ps (a : Graph) := portCover a.l
def code (a : Graph) :=
  D.pair (a.edge.pack a.l.xs) (a.occ.tab a.os.xs (fun i => a.vert (vertex a.g i)))

def rot (a : Graph) (r : Rotation a.g) :=
  a.occ.tab a.os.xs (fun i => .pair (a.occ (r.next i)) (a.occ (r.prev i)))

def paths (a : Graph) (k : Key (Port a.E)) (r : Rotation a.g) :=
  let keys := k.prod Key.bits
  keys.tab (cross a.ps bits).xs (fun i => keys (routes r i))

def wiring (a : Graph) (k : Key (Port a.E)) (w : Wiring a.g) :=
  D.pair (a.rot w.rotation) (k.tab a.ps.xs (fun i => .pair (k (w.wire i)) (.bit (w.short i))))

noncomputable def chart (a : Graph) (w : Wiring a.g) (k : Key (Site w.short)) : ChartInput :=
  let l := siteCover a.l w.short
  ⟨_, k, l, w.h, w.j, number l part, .spare false,
   Nat.lt_trans (by decide) (degree_gt a.l w.short), w.full.2⟩
end Graph
end TreeTime
