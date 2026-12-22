import ProfileTimeRoutingJoin

/-! Compute the numerical plan without a partition solution. The full
permutation σ sets w through the H-path map. Then τ corrects wσ to π. -/
namespace Count.Profile.Routing
open TreeTime Completion

namespace Runtime

structure System where
  sites : Space
  ports : Space
  L : Type
  lk : Key L
  c : Core sites.A ports.A L
  ok : Good c

namespace System
variable (s : System)

def siteRow (i : s.sites.A) : TreeTime.D :=
  .pair ((s.sites.k.sum s.ports.k) (s.c.H i))
    (.pair ((s.sites.k.sum s.ports.k) (s.c.J i)) (s.lk (s.c.part i)))

def portRow (p : s.ports.A) : TreeTime.D :=
  .pair (s.sites.k (s.c.headH p)) (s.sites.k (s.c.headJ p))

def code : TreeTime.D := .pair (s.sites.tab s.siteRow) (s.ports.tab s.portRow)

variable {X : Type} {e : X → TreeTime.D} (b : X → System)

theorem sites_time (h : P e (fun x => (b x).code)) :
    P e (fun x => (b x).sites.code) :=
  P.keys (fun x => (b x).sites.k) (fun x => (b x).sites.l) (fun x => (b x).siteRow) h.fst

theorem ports_time (h : P e (fun x => (b x).code)) :
    P e (fun x => (b x).ports.code) :=
  P.keys (fun x => (b x).ports.k) (fun x => (b x).ports.l) (fun x => (b x).portRow) h.snd

theorem site_time (h : P e (fun x => (b x).code)) (i : ∀ x, (b x).sites.A)
    (hi : P e (fun x => (b x).sites.k (i x))) :
    P e (fun x => (b x).siteRow (i x)) :=
  P.get (fun x => (b x).sites) (fun x => (b x).siteRow) i h.fst hi

theorem port_time (h : P e (fun x => (b x).code)) (i : ∀ x, (b x).ports.A)
    (hi : P e (fun x => (b x).ports.k (i x))) :
    P e (fun x => (b x).portRow (i x)) :=
  P.get (fun x => (b x).ports) (fun x => (b x).portRow) i h.snd hi

theorem ordinary (h : P e (fun x => (b x).code))
    (r : ∀ x, Lift.Perm (b x).ports.A)
    (walk : ∀ x p, Walk (b x).c.H ((b x).c.headH p) ((r x).f p)) :
    P e (fun x => (b x).ports.fn (r x).f) := by
  have hs := sites_time b h
  have ht := ports_time b h
  apply path_time (fun x => (b x).sites) (fun x => (b x).ports)
    (fun x => (b x).c.H) (fun x => (b x).c.headH) r walk hs ht
  · refine P.build (fun x => (b x).sites) _ hs ?_
    intro Y k d i hd hi
    exact (site_time (b ∘ k) (h.pull k hd) i hi).fst
  · refine P.build (fun x => (b x).ports) _ ht ?_
    intro Y k d i hd hi
    exact (port_time (b ∘ k) (h.pull k hd) i hi).fst

end System
end Runtime

namespace Input
open Count.Profile.Routing.Runtime
variable (a : Input)

def base : Runtime.System := ⟨a.sites,a.ports,a.L,a.lk,a.c,a.ok⟩

def wide : Space := add a.sites a.ports.phases
def extended (p : Plan a.ports.A) : Runtime.System :=
  ⟨a.wide,a.banks,_,a.lk.sum Key.bits,relay a.c p,a.ok.relay_good p⟩

variable {X : Type} {e : X → TreeTime.D} (b : X → Input)

theorem port_time (h : P e (fun x => (b x).code)) (i : ∀ x, (b x).ports.A)
    (hi : P e (fun x => (b x).ports.k (i x))) :
    P e (fun x => (b x).portRow (i x)) :=
  P.get (fun x => (b x).ports) (fun x => (b x).portRow) i h.snd.snd hi

theorem ports_time (h : P e (fun x => (b x).code)) :
    P e (fun x => (b x).ports.code) :=
  P.keys (fun x => (b x).ports.k) (fun x => (b x).ports.l) (fun x => (b x).portRow) h.snd.snd

theorem base_time (h : P e (fun x => (b x).code)) :
    P e (fun x => (b x).base.code) := by
  refine h.snd.fst.pair (P.build (fun x => (b x).ports)
    (fun x => (b x).base.portRow) (ports_time b h) ?_)
  intro Y k d i hd hi
  have t := port_time (b ∘ k) (h.pull k hd) i hi
  exact t.fst.pair t.snd.fst

theorem banks_time (h : P e (fun x => (b x).code)) :
    P e (fun x => (b x).banks.code) := by
  let s (x : X) := (b x).ports
  have hs := ports_time b h
  exact add_time s (fun x => add (s x) (s x)) hs (add_time s s hs hs)

theorem plan_time (h : P e (fun x => (b x).code)) :
    ∃ a : ∀ x, Plan (b x).ports.A,
      P e (fun x => (b x).planCode (a x)) ∧ (∀ x, Full (a x).σ.f) ∧
      (∀ x p, Walk (b x).c.H ((b x).c.headH ((a x).w.f p)) ((a x).σ.f p)) ∧
      ∀ x p, (a x).w.f ((a x).τ.f ((a x).σ.f p)) = (b x).π.f p := by
  let s (x : X) := (b x).ports
  have hs := ports_time b h
  have path (x) := path_exists (s x).l (b x).ok.hinj (b x).ok.out
  let r (x) := Classical.choose (path x)
  have walk (x) : ∀ p, Walk (b x).c.H ((b x).c.headH p) ((r x).f p) :=
    Classical.choose_spec (path x)
  have hr := System.ordinary (fun x => (b x).base) (base_time b h) r walk
  obtain ⟨σ,time,full⟩ := full_time s (fun x => (b x).port) hs h.fst.snd
  let w (x) := (r x).inv.comp (σ x)
  let τ (x) := (w x).inv.comp ((b x).π.comp (σ x).inv)
  refine ⟨fun x => ⟨σ x,τ x,w x⟩,?_,full,?_,?_⟩
  · have pin : P e (fun x => (s x).fn (b x).π.f) := by
      refine P.buildFn s _ hs ?_
      intro Y k d i hd hi
      exact (port_time (b ∘ k) (h.pull k hd) i hi).snd.snd.fst
    have ri := P.inverse s (fun x => (r x).f) (fun x => (r x).g)
      (fun x => (r x).left) (fun x => (r x).right) hr
    have hw := P.compose s (fun x => (r x).g) (fun x => (σ x).f) hs ri time
    have si := P.inverse s (fun x => (σ x).f) (fun x => (σ x).g)
      (fun x => (σ x).left) (fun x => (σ x).right) time
    have wi := P.inverse s (fun x => (w x).f) (fun x => (w x).g)
      (fun x => (w x).left) (fun x => (w x).right) hw
    have mid := P.compose s (fun x => (b x).π.f) (fun x => (σ x).g) hs pin si
    have ht := P.compose s (fun x => (w x).g)
      (fun x => (b x).π.f ∘ (σ x).g) hs wi mid
    exact time.pair (ht.pair hw)
  · intro x p
    have pathx := walk x ((r x).g ((σ x).f p))
    rw [(r x).right] at pathx
    exact pathx
  · intro x p
    change (w x).f ((w x).g ((b x).π.f ((σ x).g ((σ x).f p)))) = _
    simp

#print axioms plan_time
end Input
end Count.Profile.Routing
