import ProfileRoutingCut
import ProfilePartition

/-! Public construction for every prescribed return and delay. The delay
counts all singleton and relay sites following an exit. It excludes the
core path, whose length is supplied separately. -/
namespace Count.Profile.Routing
open Lift

variable {C P L : Type}

private theorem choose_length (b : Bool) (x : Fin 3) :
    ∃ n : Nat, 1 ≤ n ∧ n ≤ 6 ∧ flip n = b ∧ Fin.ofNat 3 n = x := by
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with e | e | e <;> subst x <;> cases b
  · exact ⟨3,by decide⟩
  · exact ⟨6,by decide⟩
  · exact ⟨1,by decide⟩
  · exact ⟨4,by decide⟩
  · exact ⟨5,by decide⟩
  · exact ⟨2,by decide⟩

private theorem lengths (a : Plan P) (b : Bank P → Bool) (delay : P → Fin 3) :
    ∃ len : Bank P → Nat, (∀ i, 1 ≤ len i ∧ len i ≤ 6) ∧ flip ∘ len = b ∧
      ∀ p, Fin.ofNat 3 (duration a len p) = delay p := by
  let base (i : Bank P) := if b i then 2 else 1
  let req (p : P) := delay p - Fin.ofNat 3 (base (one p) + base (two (a.σ.f p)) + 5)
  let pick (p : P) := choose_length (b (three (a.τ.f (a.σ.f p)))) (req p)
  let extra (p : P) := Classical.choose (pick p)
  have he (p : P) : 1 ≤ extra p ∧ extra p ≤ 6 ∧
      flip (extra p) = b (three (a.τ.f (a.σ.f p))) ∧ Fin.ofNat 3 (extra p) = req p :=
    Classical.choose_spec (pick p)
  let len : Bank P → Nat
    | .inr (.inr i) => extra (a.σ.g (a.τ.g i))
    | i => base i
  have hb (i) : 1 ≤ base i ∧ base i ≤ 6 ∧ flip (base i) = b i := by
    unfold base
    cases b i <;> decide
  refine ⟨len,?_,?_,?_⟩
  · rintro (p | p | p)
    · exact ⟨(hb (one p)).1,(hb (one p)).2.1⟩
    · exact ⟨(hb (two p)).1,(hb (two p)).2.1⟩
    · exact ⟨(he _).1,(he _).2.1⟩
  · funext i
    rcases i with p | p | p
    · exact (hb (one p)).2.2
    · exact (hb (two p)).2.2
    · have h := (he (a.σ.g (a.τ.g p))).2.2.1
      rw [Perm.right,Perm.right] at h
      exact h
  · intro p
    have eq : duration a len p = base (one p) + base (two (a.σ.f p)) + 5 + extra p := by
      simp only [duration,len,one,two,three,Perm.left]
      omega
    rw [eq,mod_add,(he p).2.2.2]
    exact (show ∀ x y : Fin 3, x + (y - x) = y by decide) _ _

/-- The extra allowance records subsequent even subdivisions. The original
realization has zero allowance and uses at most seven sites per string. -/
structure Wiring (c : Core C P L) (π : Perm P) (delay : P → Fin 3) (extra : Nat := 0) where
  plan : Plan P
  len : Bank P → Nat
  ok : Good c
  bounded : ∀ i, 1 ≤ len i ∧ len i ≤ 6 + extra
  routed : ∀ p, plan.w.f (plan.τ.f (plan.σ.f p)) = π.f p
  residues : ∀ p, Fin.ofNat 3 (duration plan len p) = delay p
  fullH : Completion.Full ((relay c plan).thH len)
  fullHJ : Completion.Full ((relay c plan).thH len ∘ (relay c plan).thJ len)

theorem realize {c : Core C P L} (ok : Good c) (m : Cover C) (l : Cover P)
    (π : Perm P) (delay : P → Fin 3) : Nonempty (Wiring c π delay) := by
  obtain ⟨a,full,walk,link⟩ := plan_exists ok l π
  obtain ⟨path,b,paths,tour⟩ := euler ok l a full
  obtain ⟨len,bounded,rfl,residue⟩ := lengths a b delay
  exact ⟨⟨a,len,ok,bounded,link,residue,full_H ok m l a full walk len,
    full_HJ (ok.relay_good a) (wideCover m l) (bankCover l) len path paths tour⟩⟩

namespace Wiring

variable {c : Core C P L} {π : Perm P} {delay : P → Fin 3}
    {extra : Nat} (w : Wiring c π delay extra) (m : Cover C) (l : Cover P) (i : C)

noncomputable def H : Perm (Site C w.len) :=
  GraphSlots.asPerm _ (thread_bij (wideCover m l) (bankCover l) w.len
    (w.ok.relay_good w.plan).hinj)

noncomputable def J : Perm (Site C w.len) :=
  GraphSlots.asPerm _ (thread_bij (wideCover m l) (bankCover l) w.len
    (w.ok.relay_good w.plan).jinj)

noncomputable def partition : Partition (Site C w.len) :=
  Partition.ofFull (siteCover m l w.len) (.inl (.inl i)) (w.H m l) (w.J m l)
    (GraphSlots.number _ ((relay c w.plan).label w.len))
    (GraphSlots.number_lt _ _) w.fullH w.fullHJ

noncomputable def iso : Iso (Solutions c) (w.partition m l i).Input :=
  (relayIso c w.plan).trans
    (threadIso _ w.len (siteCover m l w.len) (w.H m l) (w.J m l) rfl rfl)

theorem iso_apply (x : Solutions c) :
    ((w.iso m l i).toFun x).val = extend w.plan w.len x.val := rfl

noncomputable def phaseIso (x : Solutions c)
    (res : P → Fin 3) (track : P → P) (h : P → Nat)
    (paths : ∀ p, Steps (c.xH x.val) (x.val.f (c.headH p)) (track p) (h p))
    (out : ∀ i, ∃ p, Walk (c.xH x.val) i p)
    (timing : ∀ p, Fin.ofNat 3 (h p) + delay (track p) = res p) :
    Iso (Phase (((w.iso m l i).toFun x).val.f ∘ (w.partition m l i).H.f))
      ((Route.mk π res).States track) :=
  cutIso c w.plan w.len x.val ⟨π,res⟩ w.routed track h paths out
    (fun p => by rw [w.residues]; exact timing p)

#print axioms iso
#print axioms phaseIso
end Wiring
#print axioms realize
end Count.Profile.Routing
