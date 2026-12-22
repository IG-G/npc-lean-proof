import ProfileTimeCore
import ProfileTimeRouting
import ProfileParity

/-! Uniform construction with a prescribed shift parity. The two
candidate tables share the same marked core and rotation. One length
is increased by six before the second table and offset are emitted. -/
namespace Count.Profile.Emit
open TreeTime Schedule

variable {X : Type} {e : X → TreeTime.D}

private theorem exponent_time (a : X → Net) (h : P e (fun x => (a x).code)) :
    P e (fun x => D.num (exponent (a x))) := by
  have v : P e (fun x => D.num (a x).wires.xs.length) :=
    (P.length (xs := fun x => (a x).wires.xs.map (a x).wkey.code) h.fst).cast
      (fun _ => by rw [List.length_map])
  have g : P e (fun x => D.num (a x).gates.xs.length) :=
    (P.length (xs := fun x => (a x).gates.xs.map
      (fun i => D.pair ((a x).gkey i) ((a x).row i))) h.snd).cast
      (fun _ => by rw [List.length_map])
  exact plus (plus (P.const e (.num 3)) (times (P.const e (.num 2)) v))
    (times (P.const e (.num 30)) g)

theorem markCount_time (a : X → Net) (L : ∀ x, List (a x).V)
    (ha : P e (fun x => (a x).code)) (hL : P e (fun x => (a x).wkey.pack (L x))) :
    P e (fun x => D.num (markCount (a x) (L x))) :=
  (Data.T_time (fun x => ⟨a x,L x⟩) (ha.pair hL)).cast
    (fun x => congrArg D.num (Data.count ⟨a x,L x⟩))

private theorem choose_time (p : Fin 2) (n : X → Nat)
    (hn : P e (fun x => D.num (n x))) {u v : X → TreeTime.D} (hu : P e u) (hv : P e v) :
    P e (fun x => if n x % 2 = p.val then u x else v x) := by
  have q := Count.half hn
  have rem : P e (fun x => D.num (n x % 2)) :=
    (Count.minus hn (plus q q)).cast (fun _ => congrArg D.num (by omega))
  refine ((rem.eq (P.const e (.num p.val))).cond hu hv).cast ?_
  intro x
  simp only [decide_eq_true_eq,D.num_inj.eq_iff]

private theorem from_partition {a : Net} {L : List a.V} (M : Marks a L)
    (size : M.T = markCount a L) {I : Type} (z : Partition I) (B : Nat)
    (e : Iso (Decorated a M.r) z.Input) (ok : ∀ y, genus z.C (z.iso.toFun (e.toFun y)).val =
      B + ones a L (wire a M.r y)) (le : z.l.xs.length ≤ 6024*M.T+6)
    (p : Fin 2) (pos : 0 < B) (par : B % 2 = p.val) (room : 2 * (B + L.length) < z.n) :
    let t : Reduction.Target := ⟨z.n,z.pos,z.C⟩
    t.degree ≤ degreeCap (markCount a L) ∧ 0 < B ∧ B % 2 = p.val ∧
      2 * (B + L.length) < t.degree ∧ Shifted t (multiplier a L) B (counts a L) := by
  refine ⟨?_,pos,par,room,from_map M size _ _ (e.trans z.iso) ok⟩
  rw [← size]
  exact Nat.le_trans z.degree_bound (Nat.mul_le_mul (Nat.mul_le_mul_left 612 le) le)

private theorem from_wire {a : Net} {L : List a.V} (M : Marks a L)
    (size : M.T = markCount a L) (ρ : GraphSlots.Rotation (netGraph M))
    (ha : Core.Alternates ρ.next) {n : Nat} (w : Closed M ρ ha n)
    (le : (partition M ρ ha w).l.xs.length ≤ 6024*M.T+6)
    (p : Fin 2) (par : shift M ρ ha w % 2 = p.val) :
    let t := (input M ρ ha).target w
    let B := shift M ρ ha w
    t.degree ≤ degreeCap (markCount a L) ∧ 0 < B ∧ B % 2 = p.val ∧
      2 * (B + L.length) < t.degree ∧ Shifted t (multiplier a L) B (counts a L) :=
  from_partition M size (partition M ρ ha w) (shift M ρ ha w) (labelToPart M ρ ha w)
    (full_genus M ρ ha w) le p (positive M ρ ha w) par (shift_bound M ρ ha w)

private def Spec (a : Net) (L : List a.V) (p : Fin 2) (t : Reduction.Target) (B : Nat) :=
  t.degree ≤ degreeCap (markCount a L) ∧ 0 < B ∧ B % 2 = p.val ∧
    2 * (B + L.length) < t.degree ∧ Shifted t (multiplier a L) B (counts a L)

private theorem choose_two (a : X → Net) (L : ∀ x, List (a x).V) (p : Fin 2)
    (t u : X → Reduction.Target) (m n : X → Nat)
    (ht : P e (fun x => D.pair (.table (Reduction.tableEntries (t x))) (.num (m x))))
    (hu : P e (fun x => D.pair (.table (Reduction.tableEntries (u x))) (.num (n x))))
    (first : ∀ x, m x % 2 = p.val → Spec (a x) (L x) p (t x) (m x))
    (other : ∀ x, n x % 2 = p.val → Spec (a x) (L x) p (u x) (n x))
    (sum : ∀ x, m x % 2 + n x % 2 = 1) :
    ∃ (y : X → Reduction.Target) (B : X → Nat),
      P e (fun x => D.table (Reduction.tableEntries (y x))) ∧
      P e (fun x => D.num (B x)) ∧ ∀ x, Spec (a x) (L x) p (y x) (B x) := by
  let y (x : X) := if m x % 2 = p.val then t x else u x
  let B (x : X) := if m x % 2 = p.val then m x else n x
  refine ⟨y,B,(choose_time p m ht.snd ht.fst hu.fst).cast ?_,choose_time p m ht.snd ht.snd hu.snd
    |>.cast ?_,?_⟩
  · intro x
    unfold y
    split <;> rfl
  · intro x
    unfold B
    split <;> rfl
  · intro x
    unfold y B
    split
    · exact first x ‹_›
    · exact other x (by have := sum x; omega)

private theorem choose_wire {a : Net} {L : List a.V} (M : Marks a L)
    (size : M.T = markCount a L) (ρ : GraphSlots.Rotation (netGraph M))
    (ha : Core.Alternates ρ.next) (w : Closed M ρ ha) (p : Fin 2) :
    let b := input M ρ ha
    let v := w.pad b.port
    (shift M ρ ha w % 2 = p.val → Spec a L p (b.target w) (shift M ρ ha w)) ∧
    (shift M ρ ha v % 2 = p.val → Spec a L p (b.target v) (shift M ρ ha v)) := by
  have bound := site_limit M ρ ha w
  refine ⟨from_wire M size ρ ha w (Nat.le_trans bound (Nat.le_add_right _ _)) p,
    from_wire M size ρ ha _ ?_ p⟩
  exact Nat.le_trans (Nat.le_of_eq (w.pad_size (sitesOf M) (portsOf M) (anchor M)
    (input M ρ ha).port)) (Nat.add_le_add_right bound _)

theorem construct_bound (a : X → Net) (L : ∀ x, List (a x).V)
    (ha : P e (fun x => (a x).code)) (hL : P e (fun x => (a x).wkey.pack (L x))) (p : Fin 2) :
    ∃ (t : X → Reduction.Target) (B : X → Nat),
      P e (fun x => D.table (Reduction.tableEntries (t x))) ∧
      P e (fun x => D.num (B x)) ∧
      P e (fun x => D.num (exponent (a x) + markCount (a x) (L x))) ∧
      ∀ x, (t x).degree ≤ degreeCap (markCount (a x) (L x)) ∧
        0 < B x ∧ B x % 2 = p.val ∧
        2 * (B x + (L x).length) < (t x).degree ∧
        Shifted (t x) (multiplier (a x) (L x)) (B x) (counts (a x) (L x)) := by
  obtain ⟨M,ρ,alt,size,hb⟩ := core_time a L ha hL
  let b (x) := input (M x) (ρ x) (alt x)
  obtain ⟨w,hw⟩ := Routing.wiring_time b hb
  let v (x) := (w x).pad (b x).port
  have hv := Routing.pad_time b w hb hw
  have hc := markCount_time a L ha hL
  have hT : P e (fun x => D.num (M x).T) := hc.cast (fun x => congrArg D.num (size x).symm)
  have hk : P e (fun x => D.num (L x).length) :=
    (P.length (xs := fun x => (L x).map (a x).wkey.code) hL).cast
      (fun _ => by rw [List.length_map])
  have ht := Routing.print_shift_time b w hb hw hT hk
  have hu := Routing.print_shift_time b v hb hv hT hk
  have ok (x) := choose_wire (M x) (size x) (ρ x) (alt x) (w x) p
  obtain ⟨t,B,tab,num,spec⟩ := choose_two a L p (fun x => (b x).target (w x))
    (fun x => (b x).target (v x)) (fun x => shift (M x) (ρ x) (alt x) (w x))
    (fun x => shift (M x) (ρ x) (alt x) (v x)) ht hu
    (fun x => (ok x).1) (fun x => (ok x).2)
    (fun x => Schedule.flip (M x) (ρ x) (alt x) (w x) (b x).port)
  exact ⟨t,B,tab,num,plus (exponent_time a ha) hc,spec⟩

theorem construct (a : X → Net) (L : ∀ x, List (a x).V)
    (ha : P e (fun x => (a x).code)) (hL : P e (fun x => (a x).wkey.pack (L x))) (p : Fin 2) :
    ∃ (t : X → Reduction.Target) (B : X → Nat),
      P e (fun x => D.table (Reduction.tableEntries (t x))) ∧
      P e (fun x => D.num (B x)) ∧
      P e (fun x => D.num (exponent (a x) + markCount (a x) (L x))) ∧
      ∀ x, (t x).degree ≤ degreeCap (markCount (a x) (L x)) ∧
        0 < B x ∧ B x % 2 = p.val ∧
        Shifted (t x) (multiplier (a x) (L x)) (B x) (counts (a x) (L x)) := by
  obtain ⟨t,B,ht,hB,hex,spec⟩ := construct_bound a L ha hL p
  refine ⟨t,B,ht,hB,hex,fun x => ?_⟩
  obtain ⟨le,pos,par,_,eq⟩ := spec x
  exact ⟨le,pos,par,eq⟩

#print axioms construct_bound
#print axioms construct
end Count.Profile.Emit
