import SixSites
import SixLookup

namespace Six

/-- The finite exhaustion statement, separated from the arithmetic
and the construction of each solution. -/
def Exhaustive : Prop :=
  ∀ {A : Type} {T C : Lift.Perm A} {m : I → A} {s : I → I} {d e : Vec},
    Target C.f m → Arcs T.f m s d → Arcs (phys C.f T.f) m nextM e →
    Covered (phys C.f T.f) m → Function.Injective s → (List.ofFn d).sum % 3 = 0 →
    ∃ p ∈ fullTable, ∃ q, s = p.ret ∧ d = p.seg q

end Six
