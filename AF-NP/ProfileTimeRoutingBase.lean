import ProfileRouting
import ProfileRoutingParity
import WiringTime
import PrintTime

/-! Uniform encoding of a finite open core, together with the requested
return on its ports and the desired delay after each exit. -/
namespace Count.Profile.Routing
open TreeTime

structure Input where
  sites : Space
  ports : Space
  L : Type
  lk : Key L
  c : Core sites.A ports.A L
  ok : Good c
  anchor : sites.A
  port : ports.A
  π : Lift.Perm ports.A
  delay : ports.A → Fin 3

namespace Input
variable (a : Input)

def siteRow (i : a.sites.A) : TreeTime.D :=
  .pair ((a.sites.k.sum a.ports.k) (a.c.H i))
    (.pair ((a.sites.k.sum a.ports.k) (a.c.J i)) (a.lk (a.c.part i)))

def portRow (p : a.ports.A) : TreeTime.D :=
  .pair (a.sites.k (a.c.headH p)) (.pair (a.sites.k (a.c.headJ p))
    (.pair (a.ports.k (a.π.f p)) (.num (a.delay p).val)))

def code : TreeTime.D :=
  .pair (.pair (a.sites.k a.anchor) (a.ports.k a.port))
    (.pair (a.sites.tab a.siteRow) (a.ports.tab a.portRow))

abbrev Closed (extra : Nat := 0) := Wiring a.c a.π a.delay extra

def banks : Space :=
  ⟨_,a.ports.k.sum (a.ports.k.sum a.ports.k),bankCover a.ports.l⟩

def planCode (v : Plan a.ports.A) : TreeTime.D :=
  .pair (a.ports.fn v.σ.f) (.pair (a.ports.fn v.τ.f) (a.ports.fn v.w.f))

def lenCode (len : Bank a.ports.A → Nat) := a.banks.tab fun b => .num (len b)

def wireCode {extra : Nat} (w : a.Closed extra) : TreeTime.D :=
  .pair (a.planCode w.plan) (a.lenCode w.len)

end Input
end Count.Profile.Routing
