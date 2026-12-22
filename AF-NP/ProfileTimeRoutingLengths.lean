import ProfileTimeRoutingEuler

/-! Six consecutive choices suffice for each prescribed phase and
residue. Put the adjustable residue on the first bank so its port is
already the correct index for the delay. -/
namespace Count.Profile.Routing
open TreeTime Completion

namespace Runtime

private def pickLen (b : Bool) (z : Fin 3) : Nat :=
  if b then (if z = 0 then 6 else if z = 1 then 4 else 2)
  else (if z = 0 then 3 else if z = 1 then 1 else 5)

private theorem pick_spec : ∀ b z, 1 ≤ pickLen b z ∧ pickLen b z ≤ 6 ∧
    flip (pickLen b z) = b ∧ Fin.ofNat 3 (pickLen b z) = z := by decide

private def req {A : Type} (delay : A → Fin 3) : Bank A → Fin 3
  | .inl p => delay p - 2
  | .inr _ => 0

def lengths {A : Type} (delay : A → Fin 3) (b : Bank A → Bool) (i : Bank A) :=
  pickLen (b i) (req delay i)

theorem len_ok {A : Type} (delay : A → Fin 3) (b : Bank A → Bool) (a : Plan A) :
    (∀ i, 1 ≤ lengths delay b i ∧ lengths delay b i ≤ 6) ∧ flip ∘ lengths delay b = b ∧
      ∀ p, Fin.ofNat 3 (duration a (lengths delay b) p) = delay p := by
  refine ⟨fun i => ?_,funext fun i => (pick_spec (b i) (req delay i)).2.2.1,fun p => ?_⟩
  · have t := pick_spec (b i) (req delay i)
    exact ⟨t.1,t.2.1⟩
  · have val (i : Bank A) : Fin.ofNat 3 (lengths delay b i) = req delay i :=
      (pick_spec _ _).2.2.2
    rw [duration,mod_add,mod_add,mod_add,val,val,val]
    exact (show ∀ z : Fin 3, z - 2 + 0 + 0 + Fin.ofNat 3 5 = z by decide) _

variable {X : Type} {e : X → TreeTime.D}

private theorem pick_time {b : X → Bool} {z : X → Fin 3} (f : Bool → Fin 3 → TreeTime.D)
    (hb : P e (fun x => TreeTime.D.bit (b x))) (hz : P e (fun x => TreeTime.D.num (z x).val)) :
    P e (fun x => f (b x) (z x)) := by
  have side (q : Bool) : P e (fun x => f q (z x)) := by
    refine ((hz.eq (P.const e (.num 0))).cond (P.const e (f q 0))
      ((hz.eq (P.const e (.num 1))).cond (P.const e (f q 1)) (P.const e (f q 2)))).cast ?_
    intro x
    rcases (show z x = 0 ∨ z x = 1 ∨ z x = 2 by omega) with h | h | h <;> rw [h] <;> rfl
  refine (hb.cond (side true) (side false)).cast ?_
  intro x; cases b x <;> rfl

theorem lengths_time (a : X → Input) (b : ∀ x, Bank (a x).ports.A → Bool)
    (h : P e (fun x => (a x).code)) (hb : P e (fun x => (a x).banks.flags (b x))) :
    P e (fun x => (a x).lenCode (lengths (a x).delay (b x))) := by
  have point : P.Each e (fun x => (a x).banks.k)
      (fun x i => .num (lengths (a x).delay (b x) i)) := by
    apply P.Each.sum (fun x => (a x).ports.k) (fun x => (a x).ports.k.sum (a x).ports.k)
    · apply P.Each.intro
      intro Y r d i hd hi
      have flag := P.get (fun y => (a (r y)).banks) (fun y p => .bit (b (r y) p))
        (fun y => one (i y)) (hb.pull r hd) (hi.tag false)
      have del := (Input.port_time (a ∘ r) (h.pull r hd) i hi).snd.snd.snd
      exact pick_time (b := fun y => b (r y) (one (i y)))
        (z := fun y => (a (r y)).delay (i y)) (fun v j => .num (pickLen v (j-2))) flag del
    · apply P.Each.intro
      intro Y r d i hd hi
      have flag := P.get (fun y => (a (r y)).banks) (fun y p => .bit (b (r y) p))
        (fun y => .inr (i y)) (hb.pull r hd) (hi.tag true)
      exact pick_time (b := fun y => b (r y) (.inr (i y))) (z := fun _ => 0)
        (fun v j => .num (pickLen v j)) flag (P.const _ _)
  exact P.build (fun x => (a x).banks) _ (Input.banks_time a h)
    (fun r _ i hr => point.call r i hr)

end Runtime

variable {X : Type} {e : X → TreeTime.D}

theorem wiring_time (a : X → Input) (h : P e (fun x => (a x).code)) :
    ∃ w : ∀ x, (a x).Closed, P e (fun x => (a x).wireCode (w x)) := by
  obtain ⟨plan,hp,full,walk,route⟩ := Input.plan_time a h
  obtain ⟨b,hb,alt⟩ := Input.euler_time a plan h hp full
  have ok (x) := Runtime.len_ok (a x).delay (b x) (plan x)
  let w (x : X) : (a x).Closed :=
    ⟨plan x,Runtime.lengths (a x).delay (b x),(a x).ok,(ok x).1,route x,(ok x).2.2,
      full_H (a x).ok (a x).sites.l (a x).ports.l _ (full x) (walk x) _,
      alt x _ (ok x).2.1⟩
  exact ⟨w,hp.pair (Runtime.lengths_time a b h hb)⟩

theorem pad_time (a : X → Input) {n : Nat} (w : ∀ x, (a x).Closed n)
    (h : P e (fun x => (a x).code)) (hw : P e (fun x => (a x).wireCode (w x))) :
    P e (fun x => (a x).wireCode ((w x).pad (a x).port)) := by
  refine hw.fst.pair (P.build (fun x => (a x).banks)
    (fun x j => .num (((w x).pad (a x).port).len j)) (Input.banks_time a h) ?_)
  intro Y r d i hd hi
  let s (y : Y) := (a (r y)).banks
  have old := P.get s (fun y j => .num ((w (r y)).len j)) i (hw.snd.pull r hd) hi
  have same := P.same s i (fun y => one (a (r y)).port) hi ((h.fst.snd.pull r hd).tag false)
  refine (same.ite (Count.plus old (P.const d (.num 6))) old).cast ?_
  intro y
  refine Eq.trans ?_ (congrArg TreeTime.D.num
    ((w (r y)).pad_len (a (r y)).port (i y))).symm
  split <;> split <;> first | rfl | contradiction

#print axioms wiring_time
#print axioms pad_time
end Count.Profile.Routing
