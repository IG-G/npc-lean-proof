import PrintTable
import NatTime
import ListTime
namespace TreeTime
open Lift
structure ChartInput where
  I : Type
  k : Key I
  l : Cover I
  H : Perm I
  J : Perm I
  parts : I → Nat
  a : I
  pos : 0 < l.xs.length
  full : Full (fun i => H.f (J.f i))

namespace ChartInput
def code (z : ChartInput) :=
  D.pair (z.k z.a) (z.k.tab z.l.xs (fun i =>
    .pair (z.k (z.H.f i)) (.pair (z.k (z.J.f i)) (.num (z.parts i)))))

def chart (z : ChartInput) := Lift.encode z.H z.J z.parts z.l.xs.length z.pos

noncomputable def target (z : ChartInput) : Reduction.Target := by
  classical
  exact ⟨(z.chart.cover z.l).xs.length,
    List.length_pos_of_mem ((z.chart.cover z.l).all (.A z.a)),
    z.chart.output z.l z.a z.full⟩
end ChartInput
end TreeTime
