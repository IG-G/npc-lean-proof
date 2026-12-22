import ProfileTimeRoutingRelay

/-! Follow both phases of the alternating track and make the phase
choices before fixing the three banks of lengths. -/
namespace Count.Profile.Routing
open TreeTime Completion

variable {X : Type} {e : X → TreeTime.D}

namespace Runtime.System
variable (b : X → Runtime.System)

private theorem withPhase (f : ∀ x, (b x).sites.A ⊕ (b x).ports.A) (z : X → Bool)
    (hf : P e (fun x => ((b x).sites.k.sum (b x).ports.k) (f x)))
    (hz : P e (fun x => TreeTime.D.bit (z x))) :
    P e (fun x => ((b x).sites.phases.k.sum (b x).ports.phases.k)
      (Sum.map (fun i => (i,!(z x))) (fun p => (p,z x)) (f x))) := by
  refine (hf.fst.pair (hf.snd.pair (P.cond (t := fun x => match f x with
    | .inl _ => false | .inr _ => true) ?_ hz hz.invBit))).cast ?_
  · refine hf.fst.cast ?_
    intro x; cases f x <;> rfl
  · intro x; cases f x <;> rfl

theorem alternate (h : P e (fun x => (b x).code))
    (path : ∀ x, Lift.Perm (b x).ports.phases.A)
    (walk : ∀ x p, Walk (b x).c.alt ((b x).c.headAlt p) ((path x).f p)) :
    P e (fun x => (b x).ports.phases.fn (path x).f) := by
  have hs := P.phases (fun x => (b x).sites) (sites_time b h)
  have ht := P.phases (fun x => (b x).ports) (ports_time b h)
  apply path_time (fun x => (b x).sites.phases) (fun x => (b x).ports.phases)
    (fun x => (b x).c.alt) (fun x => (b x).c.headAlt) path walk hs ht
  · refine P.build (fun x => (b x).sites.phases) _ hs ?_
    intro Y r d i hd hi
    have old := site_time (b ∘ r) (h.pull r hd) (fun y => (i y).1) hi.fst
    have h0 := withPhase (b ∘ r) (fun y => (b (r y)).c.H (i y).1)
      (fun _ => false) old.fst (P.const d _)
    have h1 := withPhase (b ∘ r) (fun y => (b (r y)).c.J (i y).1)
      (fun _ => true) old.snd.fst (P.const d _)
    refine (P.cond (t := fun y => (i y).2) hi.snd h1 h0).cast ?_
    intro y
    cases i y with
    | mk _ b => cases b <;> rfl
  · refine P.build (fun x => (b x).ports.phases) _ ht ?_
    intro Y r d p hd hp
    have old := port_time (b ∘ r) (h.pull r hd) (fun y => (p y).1) hp.fst
    refine ((P.cond (t := fun y => (p y).2) hp.snd old.snd old.fst).pair
      (P.invBit (a := fun y => (p y).2) hp.snd)).cast ?_
    intro y
    cases p y with
    | mk _ b => cases b <;> rfl
end Runtime.System

namespace Input

theorem euler_time (b : X → Input) (a : ∀ x, Plan (b x).ports.A)
    (h : P e (fun x => (b x).code)) (ha : P e (fun x => (b x).planCode (a x)))
    (full : ∀ x, Full (a x).σ.f) :
    ∃ choice : ∀ x, Bank (b x).ports.A → Bool,
      P e (fun x => (b x).banks.flags (choice x)) ∧
      ∀ x len, flip ∘ len = choice x →
        Full ((relay (b x).c (a x)).thH len ∘ (relay (b x).c (a x)).thJ len) := by
  let s (x : X) := (b x).extended (a x)
  have ex (x) := path_exists (s x).ports.phases.l (s x).ok.alt_inj (s x).ok.alt
  let path (x) := Classical.choose (ex x)
  have walk (x) : ∀ p, Walk (s x).c.alt ((s x).c.headAlt p) ((path x).f p) :=
    Classical.choose_spec (ex x)
  have hp := Runtime.System.alternate s (extended_time b a h ha) path walk
  obtain ⟨choice,time,joins⟩ :=
    Runtime.tracks_time (fun x => (b x).banks) path (banks_time b h) hp
  refine ⟨choice,time,?_⟩
  intro x len eq
  apply full_HJ (s x).ok (s x).sites.l (s x).ports.l len (path x) (walk x)
  have shift : (flip ∘ len : (s x).ports.A → Bool) = choice x := eq
  rw [shift]
  have bij : Bijective (path x).f := ⟨(path x).inj,fun k => ⟨_,(path x).right k⟩⟩
  refine fullBanksOfJoined (b x).ports.l (a x) (full x) bij ?_ ?_ ?_ _ (joins x)
  · intro i
    apply (walk x (one i,false)).stop_eq
    simp [Core.headAlt,Core.alt,relay,one,entry,enlarge,s,extended]
    rfl
  · intro i
    exact (walk x (one i,true)).stop_eq rfl
  · intro i
    apply (walk x (two i,false)).stop_eq
    simp [Core.headAlt,Core.alt,relay,two,entry,enlarge,s,extended]
    rfl

#print axioms euler_time
end Input
end Count.Profile.Routing
