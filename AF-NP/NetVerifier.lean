import NPTime
import CoverTime
import TreeCost

/-! A certificate for a network lists the identifiers of true wires.
Every tree describes an assignment by membership. Repeated identifiers
and unrelated entries are harmless. A satisfying assignment always has
a certificate no larger than the wire list printed by the generator. -/
namespace TreeTime
open CircuitSAT
variable {X : Type} {e : X → D}

namespace Net

private def marked (z i : D) := decide (i ∈ z.items)

private theorem testMarked {z i : X → D} (h : P e z) (u : P e i) :
    P e (fun x => D.bit (marked (z x) (i x))) := by
  have items : P e (fun x => D.list (z x).items) := h.cast (fun x => (D.list_items _).symm)
  refine (((items.idxOf u).eq items.length).eq (P.const e (.bit false))).cast ?_
  intro x
  by_cases hx : i x ∈ (z x).items
  · have ne : D.num ((z x).items.idxOf (i x)) ≠ D.num (z x).items.length :=
      fun h => Nat.ne_of_lt (List.idxOf_lt_length_iff.mpr hx) (D.num_inj h)
    simp [marked, hx, ne]
  · simp [marked, hx, List.idxOf_eq_length hx]

private def checkGate (z t : D) :=
  let x := marked z t.snd.fst
  if t.fst = .bit true then
    decide (marked z t.snd.snd.snd = !(x && marked z t.snd.snd.fst))
  else decide (t.snd.snd = D.bit x)

private theorem check_gate {V : Type} (k : Key V) (z : D) (g : Gate V) :
    checkGate z (gateCode k g) = true ↔ g.Holds (fun v => marked z (k v)) := by
  cases g with
  | nand => simp [checkGate,gateCode,Gate.Holds]
  | pin i b =>
    change decide (D.bit b = D.bit (marked z (k i))) = true ↔ marked z (k i) = b
    rw [decide_eq_true_eq]
    exact ⟨fun h => (Key.bits.inj (a₁ := b) (a₂ := marked z (k i)) h).symm,
      fun h => congrArg D.bit h.symm⟩

private theorem gateTest {z t : X → D} (h : P e z) (u : P e t) :
    P e (fun x => D.bit (checkGate (z x) (t x))) := by
  let yes := P.const e (D.bit true)
  have a := testMarked h u.snd.fst
  have b := testMarked h u.snd.snd.fst
  have c := testMarked h u.snd.snd.snd
  have conj : P e (fun x => D.bit
      (marked (z x) (t x).snd.fst && marked (z x) (t x).snd.snd.fst)) :=
    (a.cond b (P.const e (.bit false))).cast (fun x => by
      cases marked (z x) (t x).snd.fst <;> rfl)
  let d := conj.eq (P.const e (.bit false))
  refine ((u.fst.eq yes).cond (c.eq d) (u.snd.snd.eq a)).cast ?_
  intro x
  unfold checkGate
  split
  · rename_i eq
    simp only [decide_eq_true_eq] at eq
    rw [ite_eq_left eq]
    cases marked (z x) (t x).snd.fst <;>
      cases marked (z x) (t x).snd.snd.fst <;> cases marked (z x) (t x).snd.snd.snd <;> rfl
  · rename_i ne
    rw [ite_eq_right (fun k => ne (decide_eq_true k))]

def assignment (a : Net) (z : D) (i : a.V) := marked z (a.wkey i)

def certificate (a : Net) (s : a.V → Bool) := a.wkey.pack (a.wires.xs.filter s)

theorem readBack (a : Net) (s : a.V → Bool) :
    a.assignment (a.certificate s) = s := by
  funext i
  have iff : a.wkey i ∈ (a.certificate s).items ↔ s i = true := by
    simp only [certificate,Key.pack,D.items_list,List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨j,⟨_,h⟩,eq⟩
      exact a.wkey.inj eq ▸ h
    · exact fun h => ⟨i,⟨a.wires.all i,h⟩,rfl⟩
  simp [assignment, marked, iff]

theorem certificate_bound (a : Net) (s : a.V → Bool) :
    (a.certificate s).size ≤ a.code.size := by
  have sub (l : List a.V) : (a.wkey.pack (l.filter s)).size ≤ (a.wkey.pack l).size := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      unfold Key.pack at *
      cases h : s i <;> simp only [List.filter_cons,h,List.map_cons,D.list,D.size,
        Bool.false_eq_true,↓reduceIte] <;> omega
  exact Nat.le_trans (sub a.wires.xs) (a.code.projection.1)

/-- The check compares a list of computed bits to one true bit per gate. -/
def check (a : Net) (z : D) :=
  decide (D.list (a.gates.xs.map (fun g => D.bit (checkGate z (a.row g)))) =
    D.list (a.gates.xs.map (fun _ => D.bit true)))

theorem check_iff (a : Net) (z : D) :
    a.check z = true ↔ a.network.Holds (a.assignment z) := by
  unfold check
  rw [decide_eq_true_eq]
  constructor
  · intro eq i
    have same := congrArg D.items eq
    rw [D.items_list,D.items_list,List.map_inj_left] at same
    exact (check_gate _ _ _).mp (Key.bits.inj (same i (a.gates.all i)))
  · intro h
    exact congrArg D.list (List.map_congr_left (fun i _ =>
      congrArg D.bit ((check_gate _ _ _).mpr (h i))))

theorem verify (a : X → Net) (z : X → D) (h : P e (fun x => (a x).code)) (u : P e z) :
    P e (fun x => D.bit ((a x).check (z x))) := by
  let k (x) := (a x).gkey
  let l (x) := (a x).gates
  let f (x) := (a x).row
  have names := P.keys k l f h.snd
  let test (x) (i : (a x).G) := D.bit (checkGate (z x) (f x i))
  refine P.eq (P.map (fun x => (l x).xs) (fun x => (k x).code) test names ?_)
    (P.map (fun x => (l x).xs) (fun x => (k x).code) (fun _ _ => D.bit true)
      names (fun _ v _ _ _ => P.const v (.bit true)))
  intro Y r v i hv hi
  exact gateTest (u.pull r hv)
    (P.lookup (fun y => k (r y)) (fun y => l (r y)) (fun y => f (r y)) i (h.snd.pull r hv) hi)

#print axioms certificate_bound
#print axioms check_iff
#print axioms verify
end Net

/-- Polynomial verification in the input size alone. Soundness even holds
for oversized certificates. The time bound covers every certificate in
the allotted range, irrespective of acceptance. -/
theorem NP.verifier {L : X → Prop} (h : NP e L) :
    ∃ (p : Prog) (b t : Poly),
      (∀ x z, p.eval (.pair (e x) z) = D.bit true → L x) ∧
      (∀ x, L x ↔ ∃ z : D, z.size ≤ b.val (e x).size ∧
        p.eval (.pair (e x) z) = D.bit true) ∧
      (∀ x (z : D), z.size ≤ b.val (e x).size → p.cost (.pair (e x) z) ≤ t.val (e x).size) := by
  obtain ⟨a,uniform,hL⟩ := h
  let src (s : X × D) := D.pair (e s.1) s.2
  obtain ⟨p,hp⟩ := Net.verify (fun s : X × D => a s.1) Prod.snd
    (uniform.pull Prod.fst (P.arg src).fst) (P.arg src).snd
  obtain ⟨gen,output⟩ := uniform
  have sound (x : X) (z : D) (accept : p.eval (.pair (e x) z) = D.bit true) : L x := by
    have read : (a x).check z = true := Key.bits.inj ((hp (x,z)).symm.trans accept)
    exact (hL x).mpr ⟨_, ((a x).check_iff z).mp read⟩
  let total := Poly.X + gen.bound + Poly.lit 1
  refine ⟨p,gen.bound,total.subst p.bound,sound,?_,?_⟩
  · intro x
    constructor
    · intro yes
      obtain ⟨v,hv⟩ := (hL x).mp yes
      let z := (a x).certificate v
      have accept : (a x).check z = true :=
        ((a x).check_iff z).mpr (by unfold z; rw [Net.readBack]; exact hv)
      refine ⟨z,Nat.le_trans ((a x).certificate_bound v) ?_,
        (hp (x,z)).trans (congrArg D.bit accept)⟩
      have le := gen.cost_bound (e x)
      rw [output] at le
      exact Nat.le_trans (Nat.le_add_left _ _) le
    · rintro ⟨z,_,ok⟩
      exact sound x z ok
  · intro x z hz
    have le : (D.pair (e x) z).size ≤ total.val (e x).size := by
      simp only [total,D.size,Poly.val]
      omega
    rw [Poly.val_subst]
    exact Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (p.cost_bound _) (p.bound.mono le))

#print axioms NP.verifier
end TreeTime
