import ProfileTimeSelector
import ProfileTimeConstructor

/-! Uniform one- and two-score queries. Both branches of a selector can
be kept nonempty without changing a difference or its sign. -/
namespace Count.Profile.Emit
open TreeTime TapeBridge Evaluation
variable {X : Type} {e : X → TreeTime.D}

theorem table_time (t : X → Reduction.Target)
    (ht : P e (fun x => D.table (Reduction.tableEntries (t x)))) :
    P e (fun x => word (printed (t x))) ∧ P e (fun x => D.num (t x).degree) := by
  refine ⟨Binary.encode_time.pull (fun x => Reduction.tableEntries (t x)) ht,?_⟩
  exact (P.length (xs := fun x => (Reduction.tableEntries (t x)).map D.num) ht).cast
    (fun x => by rw [List.length_map,Reduction.tableEntries_length])

def PairProgram (e : X → TreeTime.D) (u v : X → Nat) : Prop :=
  ∃ (t : X → Reduction.Target) (B E : X → Nat),
    P e (fun x => word (printed (t x))) ∧ P e (fun x => D.num (B x)) ∧
    P e (fun x => D.num (E x)) ∧ P e (fun x => D.num (t x).degree) ∧
    ∀ x, B x % 2 = 0 ∧ Two (coeff (t x)) (t x).degree (B x) (6*2^(E x)) (u x) (v x)

theorem query (a : X → Net) (L : ∀ x, List (a x).V)
    (ha : P e (fun x => (a x).code)) (hL : P e (fun x => (a x).wkey.pack (L x)))
    (u v : X → Nat) (hist : ∀ x j, counts (a x) (L x) j = ([u x,v x][j]?).getD 0) :
    PairProgram e u v := by
  obtain ⟨t,B,ht,hB,hE,hs⟩ := construct a L ha hL 0
  obtain ⟨h,n⟩ := table_time t ht
  refine ⟨t,B,_,h,hB,hE,n,fun x => ?_⟩
  obtain ⟨_,_,p,r⟩ := hs x
  exact ⟨p, Two.of_shift (coeff_cap (t x)) r.1 (fun j => by rw [r.2,hist]; rfl)⟩

theorem two (a b : X → Net) (ha : P e (fun x => (a x).code))
    (hb : P e (fun x => (b x).code)) :
    PairProgram e (fun x => card (Labellings (a x))) (fun x => card (Labellings (b x))) :=
  query (fun x => Selector.net (a x) (b x)) (fun x => [Selector.mark (a x) (b x)])
    (Selector.net_time a b ha hb) (Selector.marks_time a b) _ _
    (fun x => Selector.histogram (a x) (b x))

theorem mono {f : FunctionOnWords} (hf : SharpP f) :
    PairProgram word f (fun _ => 0) := by
  obtain ⟨a,h,cnt⟩ := hf.network
  exact query a (fun _ => []) h (P.const word .nil) f (fun _ => 0)
    (fun w j => by rw [score_zero,(cnt w).eq])

private theorem branch {f : FunctionOnWords} (hf : SharpP f) (d : Nat) :
    ∃ a : Bits → Net, P word (fun w => (a w).code) ∧
      ∀ w, card (Labellings (a w)) = d*(f w+1) := by
  obtain ⟨a,h,cnt⟩ := hf.network
  let c (w) := Selector.net (a w) Selector.unit
  have hc := Selector.net_time a (fun _ => Selector.unit) h (P.const word Selector.unit.code)
  refine ⟨fun w => Selector.copies (c w) d,Selector.copies_time c hc d,fun w => ?_⟩
  unfold c
  rw [Selector.copies_card,Selector.total,Selector.unit_card,(cnt w).eq]

theorem weighted_pair {f g : FunctionOnWords} (hf : SharpP f) (hg : SharpP g) (d b : Nat) :
    PairProgram word (fun w => d*(f w+1)) (fun w => b*(g w+1)) := by
  obtain ⟨a,ha,ca⟩ := branch hf d
  obtain ⟨c,hc,cc⟩ := branch hg b
  rw [← funext ca,← funext cc]
  exact two a c ha hc

#print axioms two
#print axioms mono
#print axioms weighted_pair
end Count.Profile.Emit
