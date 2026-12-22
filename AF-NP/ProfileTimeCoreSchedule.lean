import ProfileTimeCoreSites

/-! Generating the return and required delay for a copy source.
We never have to print the numbering of the unused complement. Its
two copies are paired at the same occurrence. At each marked position
the eight tags and their point maps are fixed finite tables. -/
namespace Count.Profile.Emit.Data
open TreeTime GraphSAT Core FourPositions
open GraphSlots (Occ)
open Schedule (Ed wiring portIso sourcesIso)
open Route (Eight)

noncomputable section
variable (d : Data)

def target (p : Port (Ed d.T)) : TreeTime.D :=
  let r := wiring d.M.e
  .pair (port d.gr (r.link.f p)) (.num (r.res p - Fin.ofNat 3 (len p)).val)

private def free (o : Occ (Ed d.T)) (k : Bool) (x : Point) : TreeTime.D :=
  .pair (port d.gr (.dup (o,!k) true x))
    (.num ((Route.pair.res (k,x) - Fin.ofNat 3 2).val))

private def used (j : Fin d.L.length) (b c k : Bool) (x : Point) : TreeTime.D :=
  let t := (Eight.tag.invFun (b,c,k),x)
  let y := Eight.advance t
  let v := Eight.tag.toFun y.1
  .pair (port d.gr (.dup (d.select (j,v.1,v.2.1),v.2.2) true y.2))
    (.num ((Eight.wiring.res t - Fin.ofNat 3 2).val))

private theorem unused (o : Occ (Ed d.T)) (no : ∀ t, o ≠ d.select t) (k : Bool) (x : Point) :
    d.target (.dup (o,k) true x) = d.free o k x := by
  obtain ⟨j,h⟩ := d.M.e.surj o
  cases j with
  | inl j =>
    rw [← h]
    simp only [target,wiring,Route.rename,portIso,sourcesIso,d.M.e.left]
    rfl
  | inr t => exact absurd (h.symm.trans (d.marked t)) (no t)

private theorem taken (j : Fin d.L.length) (b c k : Bool) (x : Point) :
    d.target (.dup (d.select (j,b,c),k) true x) = d.used j b c k x := by
  dsimp only [used]
  rw [← d.marked,← d.marked]
  simp only [target,wiring,Route.rename,portIso,sourcesIso,d.M.e.left]
  rfl

private def atEntry (i : d.Entry) (p : Pos) (u v : Bool) : Occ (Ed d.T) :=
  (((d.idx.invFun i,p),u),v)

private theorem selected_at (i : d.Entry) (p : Pos) (u v : Bool)
    (t : Fin d.L.length × Bool × Bool) (h : d.atEntry i p u v = d.select t) :
    i = .inr (t.1,t.2.1) ∧ p = .left ∧ u = v := by
  obtain ⟨w,hv⟩ := Prod.mk.inj h
  obtain ⟨q,hu⟩ := Prod.mk.inj w
  obtain ⟨eq,hp⟩ := Prod.mk.inj q
  exact ⟨d.idx.symm.inj eq,hp,hu.trans hv.symm⟩

private theorem tested (z : Fin d.L.length × Bool) (p : Pos) (u v k : Bool) (x : Point) :
    d.target (.dup (d.atEntry (.inr z) p u v,k) true x) =
      if p = .left ∧ u = v then d.used z.1 z.2 v k x else
        d.free (d.atEntry (.inr z) p u v) k x := by
  split
  · next h =>
      obtain ⟨rfl,rfl⟩ := h
      exact d.taken z.1 z.2 u k x
  · next h =>
      exact d.unused _ (fun t eq => h (d.selected_at _ _ _ _ t eq).2) _ _

variable {X : Type} {e : X → TreeTime.D} (d : X → Data)

private theorem free_time (o : ∀ x, Occ (Ed (d x).T)) (k : X → Bool) (i : X → Point)
    (ho : P e (fun x => (d x).gr.occ (o x)))
    (hk : P e (fun x => D.bit (k x))) (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => (d x).free (o x) (k x) (i x)) := by
  refine P.boolCases (v := fun x b => (d x).free (o x) b (i x)) hk ?_
  intro b
  exact ((((ho.pair (P.const _ (.bit (!b)))).pair (P.const _ (.bit true))).pair hi).label 1).pair
    (P.const _ (.num ((Route.pair.res (b,.A) - Fin.ofNat 3 2).val)))

variable (hd : P e (fun x => (d x).code))
include hd

private theorem used_time (j : ∀ x, Fin (d x).L.length) (b c k : X → Bool) (i : X → Point)
    (hj : P e (fun x => Key.fin _ (j x))) (hb : P e (fun x => D.bit (b x)))
    (hc : P e (fun x => D.bit (c x))) (hk : P e (fun x => D.bit (k x)))
    (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => (d x).used (j x) (b x) (c x) (k x) (i x)) := by
  refine P.boolCases (v := fun x a => (d x).used (j x) a (c x) (k x) (i x)) hb ?_
  intro a
  refine P.boolCases (v := fun x r => (d x).used (j x) a r (k x) (i x)) hc ?_
  intro r
  refine P.boolCases (v := fun x s => (d x).used (j x) a r s (i x)) hk ?_
  intro s
  refine P.pointCases (fun x p => (d x).used (j x) a r s p) hi ?_
  intro p
  let t := (Eight.tag.invFun (a,r,s),p)
  let y := Eight.advance t
  let v := Eight.tag.toFun y.1
  have num := idx_time d hd (fun x => .inr (j x,v.1)) ((hj.pair (P.const _ (.bit v.1))).tag true)
  let role := P.const e (.bit v.2.1)
  let occ := ((num.pair (P.const _ (Key.pos .left))).pair role).pair role
  let copy := occ.pair (P.const _ (.bit v.2.2))
  exact (((copy.pair (P.const _ (.bit true))).pair (P.const _ (Key.point y.2))).label 1).pair
    (P.const _ (.num (Eight.wiring.res t - Fin.ofNat 3 2).val))

private theorem target_entry (p : X → Pos) (u v k : X → Bool) (i : X → Point)
    (hp : P e (fun x => Key.pos (p x))) (hu : P e (fun x => D.bit (u x)))
    (hv : P e (fun x => D.bit (v x))) (hk : P e (fun x => D.bit (k x)))
    (hi : P e (fun x => Key.point (i x))) :
    P.Each e (fun x => (d x).entryKey) (fun x z =>
      (d x).target (.dup ((d x).atEntry z (p x) (u x) (v x),k x) true (i x))) := by
  have usual : P.Each e (fun x => (d x).entryKey) (fun x z =>
      (d x).free ((d x).atEntry z (p x) (u x) (v x)) (k x) (i x)) := by
    apply P.Each.intro
    intro Y s w j hs hj
    have num := idx_time (d ∘ s) (hd.pull s hs) j hj
    exact free_time (d ∘ s) (fun y => (d (s y)).atEntry (j y) (p (s y)) (u (s y)) (v (s y)))
      (k ∘ s) (i ∘ s) (((num.pair (hp.pull s hs)).pair (hu.pull s hs)).pair (hv.pull s hs))
      (hk.pull s hs) (hi.pull s hs)
  refine P.Each.sum _ _ ?_ ?_
  · apply P.Each.intro
    intro Y s w j hs hj
    refine (usual.call s (fun y => .inl (j y)) hs (hj.tag false)).cast ?_
    intro y
    symm
    apply unused
    intro t h
    cases ((d (s y)).selected_at _ _ _ _ t h).1
  · apply P.Each.intro
    intro Y s w j hs hj
    have yes := used_time (d ∘ s) (hd.pull s hs) (fun y => (j y).1) (fun y => (j y).2)
      (v ∘ s) (k ∘ s) (i ∘ s) hj.fst hj.snd (hv.pull s hs) (hk.pull s hs) (hi.pull s hs)
    have no := usual.call s (fun y => .inr (j y)) hs (hj.tag true)
    have pos := (hp.pull s hs).eq (P.const _ (Key.pos .left))
    have same := (hu.pull s hs).eq (hv.pull s hs)
    refine (pos.cond (same.cond yes no) no).cast ?_
    intro y
    rw [tested]
    have eq : D.bit (u (s y)) = D.bit (v (s y)) ↔ u (s y) = v (s y) := Key.bits.inj.eq_iff
    simp only [decide_eq_true_eq,Key.pos.inj.eq_iff,eq,Function.comp_apply]
    by_cases h : p (s y) = .left <;> simp [h]

theorem source_time (o : ∀ x, Occ (Ed (d x).T)) (k : X → Bool) (i : X → Point)
    (ho : P e (fun x => (d x).gr.occ (o x)))
    (hk : P e (fun x => D.bit (k x))) (hi : P e (fun x => Key.point (i x))) :
    P e (fun x => (d x).target (.dup (o x,k x) true (i x))) := by
  let j (x : X) := (o x).1.1.1
  have h := target_entry d hd (fun x => (o x).1.1.2) (fun x => (o x).1.2)
    (fun x => (o x).2) k i ho.fst.fst.snd ho.fst.snd ho.snd hk hi
  refine (h.call id (fun x => (d x).idx.toFun (j x)) (P.arg e)
    (entry_time d hd j ho.fst.fst.fst)).cast ?_
  intro x
  simp only [id_eq,atEntry,(d x).idx.left]
  rfl

end
#print axioms source_time
end Count.Profile.Emit.Data
