import ProfileTimeRoutingPlan

/-! Print both open tables after inserting the two relays.
The third bank carries the original entrances in order w. -/
namespace Count.Profile.Routing.Input
open TreeTime
open Count.Profile.Routing.Runtime

variable {X : Type} {e : X → TreeTime.D} (b : X → Input)
  (a : ∀ x, Plan (b x).ports.A)

theorem wide_time (h : P e (fun x => (b x).code)) :
    P e (fun x => (b x).wide.code) :=
  add_time (fun x => (b x).sites) (fun x => (b x).ports.phases)
    (System.sites_time _ (base_time b h)) (P.phases (fun x => (b x).ports) (ports_time b h))

private theorem inside (g : ∀ x, (b x).sites.A ⊕ (b x).ports.A)
    (h : P e (fun x => ((b x).sites.k.sum (b x).ports.k) (g x))) :
    P e (fun x => ((b x).wide.k.sum (b x).banks.k) (Sum.map Sum.inl one (g x))) := by
  refine (h.fst.pair (h.snd.tag false)).cast ?_
  intro x
  cases g x <;> rfl

private theorem wide_rows (h : P e (fun x => (b x).code))
    (ha : P e (fun x => (b x).planCode (a x))) :
    P.Each e (fun x => (b x).wide.k) (fun x => ((b x).extended (a x)).siteRow) := by
  apply P.Each.sum (fun x => (b x).sites.k) (fun x => (b x).ports.phases.k)
  · apply P.Each.intro
    intro Y r d i hd hi
    have old := System.site_time (fun y => (b (r y)).base)
      ((base_time b h).pull r hd) i hi
    exact (inside (b ∘ r) (fun y => (b (r y)).c.H (i y)) old.fst).pair
      ((inside (b ∘ r) (fun y => (b (r y)).c.J (i y)) old.snd.fst).pair
        (old.snd.snd.tag false))
  · apply P.Each.intro
    intro Y r d i hd hi
    let s (y : Y) := (b (r y)).ports
    have hp := ha.pull r hd
    have u := P.atFn s (fun y => (a (r y)).σ.f) (fun y => (i y).1) hp.fst hi.fst
    have v := P.atFn s (fun y => (a (r y)).τ.f) (fun y => (i y).1) hp.snd.fst hi.fst
    have g := P.cond (t := fun y => (i y).2) hi.snd v u
    refine (((hi.snd.pair hi.fst).tag true |>.tag true).pair
      (((hi.snd.pair g).tag true |>.tag true).pair (hi.snd.tag true))).cast ?_
    intro y
    cases t : i y with
    | mk p flag => cases flag <;> rfl

private theorem relay_row (z : Bool) (v : ∀ x, (b x).ports.A → (b x).ports.A)
    (hv : P e (fun x => (b x).ports.fn (v x))) :
    P.Each e (fun x => (b x).ports.k) (fun x p =>
      .pair ((b x).wide.k (.inr (p,z))) ((b x).wide.k (.inr (v x (v x p),z)))) := by
  apply P.Each.intro
  intro Y r d i hd hi
  let s (y : Y) := (b (r y)).ports
  have t := P.atFn s (fun y => v (r y)) i (hv.pull r hd) hi
  have u := P.atFn s (fun y => v (r y)) (fun y => v (r y) (i y)) (hv.pull r hd) t
  exact ((hi.pair (P.const d (.bit z))).tag true).pair ((u.pair (P.const d (.bit z))).tag true)

private theorem bank_rows (h : P e (fun x => (b x).code))
    (ha : P e (fun x => (b x).planCode (a x))) :
    P.Each e (fun x => (b x).banks.k) (fun x => ((b x).extended (a x)).portRow) := by
  apply P.Each.sum (fun x => (b x).ports.k) (fun x => (b x).ports.k.sum (b x).ports.k)
  · exact relay_row b false (fun x => (a x).σ.f) ha.fst
  apply P.Each.sum (fun x => (b x).ports.k) (fun x => (b x).ports.k)
  · exact relay_row b true (fun x => (a x).τ.f) ha.snd.fst
  apply P.Each.intro
  intro Y r d i hd hi
  have w := P.atFn (fun y => (b (r y)).ports) (fun y => (a (r y)).w.f) i
    (ha.snd.snd.pull r hd) hi
  have old := port_time (b ∘ r) (h.pull r hd) (fun y => (a (r y)).w.f (i y)) w
  exact (old.fst.tag false).pair (old.snd.fst.tag false)

theorem extended_time (h : P e (fun x => (b x).code))
    (ha : P e (fun x => (b x).planCode (a x))) :
    P e (fun x => ((b x).extended (a x)).code) :=
  (P.build (fun x => (b x).wide) (fun x => ((b x).extended (a x)).siteRow) (wide_time b h)
    (fun r _ i hr => (wide_rows b a h ha).call r i hr)).pair
    (P.build (fun x => (b x).banks) (fun x => ((b x).extended (a x)).portRow) (banks_time b h)
      (fun r _ i hr => (bank_rows b a h ha).call r i hr))

#print axioms extended_time
end Count.Profile.Routing.Input
