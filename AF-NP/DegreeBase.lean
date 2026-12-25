import CompareAudit

/-! Replace a common arrow between singleton parts by two sites and a list
of sites carrying a shifted copy of the other chart's part labels. -/
namespace Count.Pad
open TreeTime
open scoped Classical

def u (z : ChartInput) := z.H.f z.a
def v (z : ChartInput) := z.H.f (u z)

structure Ready (z : ChartInput) : Prop where
  fullH : Lift.Full z.H.f
  bound : ∀ i, z.parts i < z.l.xs.length
  join : z.J.f (u z) = v z
  apart : u z ≠ v z
  first : ∀ i, z.parts i = z.parts (u z) → i = u z
  last : ∀ i, z.parts i = z.parts (v z) → i = v z

abbrev Domain (z y : ChartInput) := z.I ⊕ (Bool ⊕ Fin y.l.xs.length)

def key (z y : ChartInput) : Key (Domain z y) :=
  z.k.sum (Key.bits.sum (Key.fin y.l.xs.length))

def cover (z y : ChartInput) : Lift.Cover (Domain z y) :=
  GraphSAT.combine z.l (GraphSAT.combine GraphSlots.bits (Lift.Cover.fin y.l.xs.length))

def odd (y : ChartInput) := decide (y.l.xs.length % 2 = 1)

noncomputable def route (z y : ChartInput) (f : z.I → z.I) (flip : Bool) :
    Domain z y → Domain z y
  | .inl i => if i = u z then .inr (.inl false) else .inl (f i)
  | .inr (.inl b) => if b = flip then .inr (.inl true) else .inr (.inr ⟨0,y.pos⟩)
  | .inr (.inr i) =>
    if h : i.val + 1 < y.l.xs.length then .inr (.inr ⟨i.val + 1,h⟩) else .inl (v z)

noncomputable def PH (z y : ChartInput) := route z y z.H.f false
noncomputable def PJ (z y : ChartInput) := route z y z.J.f (odd y)

def parts (z y : ChartInput) (rev : Bool) : Domain z y → Nat
  | .inl i => (if rev then y.l.xs.length else 0) + z.parts i
  | .inr (.inl _) => z.l.xs.length + y.l.xs.length
  | .inr (.inr i) => (if rev then 0 else z.l.xs.length) + y.parts (y.l.xs.get i)

noncomputable def raw (z y : ChartInput) (rev : Bool) :=
  D.pair (key z y (.inl z.a)) ((key z y).tab (cover z y).xs (fun i =>
    .pair (key z y (PH z y i)) (.pair (key z y (PJ z y i)) (.num (parts z y rev i)))))

end Count.Pad
