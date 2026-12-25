import BinaryTime
import Completeness
import MachineTime

/-! No promises on the input word. Every output of the hardness reduction,
including a NO output, parses to a permutation of positive degree. -/
namespace TreeTime
open Reduction

def Problem (w : List Bool) := ∃ c, Binary.parse w = some c ∧ Member c

theorem to_table : ManyOne word Problem D.table Member :=
  ⟨Binary.decode,Binary.decode_time,fun w => (Binary.language w).symm⟩

theorem to_bits : ManyOne D.table Member word Problem :=
  ⟨Binary.encode,Binary.encode_time,fun c =>
    (Binary.correct c).trans (Binary.language _)⟩

theorem binary_complete : NPComplete word Problem :=
  ⟨to_table.pullback table_np,fun d L h => (table_hard d L h).trans to_bits⟩

/-- All input sizes are measured in bits, including malformed inputs. -/
def linear : Poly := .lit 4 * Poly.X + .lit 1

theorem word_le (w : List Bool) : (word w).size ≤ linear.val w.length :=
  (Binary.word_bounds w).2

theorem bitLength_le (w : List Bool) : w.length ≤ (word w).size := by
  have := (Binary.word_bounds w).1
  omega

theorem encoded_bound (t : Target) :
    (Binary.encode (tableEntries t)).length ≤ t.degree * (2 * t.degree.log2 + 3) := by
  have h : ∀ i ∈ tableEntries t, i < (tableEntries t).length := by
    intro i hi
    rw [tableEntries_length]
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact (t.table.f j).isLt
  simpa only [tableEntries_length] using Binary.table_bound (tableEntries t) h

/-- The conclusion retains the actual tables and the acceptance equivalence. -/
theorem permutation_reduction {L : List Bool → Prop} (np : NP word L) :
    ∃ (t : List Bool → Target) (p : Prog), ∀ w,
      p.eval (word w) = word (Binary.encode (tableEntries (t w))) ∧
      (L w ↔ Reached (t w).table) := by
  obtain ⟨f,h,ok⟩ := (NP_iff word L).mp np
  obtain ⟨a,ha,iff⟩ := graph_time f h
  obtain ⟨t,ht,corr⟩ := graph_reduction a ha
  obtain ⟨p,hp⟩ := Binary.encode_time.pull (fun w => tableEntries (t w)) ht
  exact ⟨t,p,fun w => ⟨hp w,(ok w).trans ((iff w).trans
    ((corr w).2.trans (member_print _)))⟩⟩

theorem machine_reduction {S A : Type} (m : TapeMachine S A) (q : Poly) :
    ∃ (t : List Bool → Target) (p : Prog) (b : Poly), ∀ w,
      let c := tableEntries (t w)
      let y := Binary.encode c
      p.eval (word w) = word y ∧
      Binary.parse y = some c ∧
      (m.Accepts w (q.val w.length) ↔ Problem y) ∧
      (m.Accepts w (q.val w.length) ↔ ∃ R : Lift.Perm (Fin (t w).degree), ∀ i,
        (t w).table.f i = R.f (R.f (Lift.physical (R.f i)))) ∧
      p.cost (word w) + y.length ≤ b.val w.length := by
  obtain ⟨t,p,h⟩ := permutation_reduction (NP_of_machine m q)
  refine ⟨t,p,linear.subst p.bound,?_⟩
  intro w
  obtain ⟨val,yes⟩ := h w
  refine ⟨val,Binary.parse_encode _,yes.trans ?_,yes,?_⟩
  · exact (member_print _).symm.trans ((Binary.correct _).trans (Binary.language _))
  · have le := Nat.le_trans (p.cost_bound (word w)) (p.bound.mono (word_le w))
    rw [val] at le
    rw [Poly.val_subst]
    exact Nat.le_trans (Nat.add_le_add_left (bitLength_le _) _) le

theorem binary_verifier :
    ∃ (v : Prog) (b t : Poly),
      (∀ w z, v.eval (.pair (word w) z) = D.bit true → Problem w) ∧
      (∀ w, Problem w ↔ ∃ z : D, z.size ≤ b.val w.length ∧
        v.eval (.pair (word w) z) = D.bit true) ∧
      (∀ w (z : D), z.size ≤ b.val w.length →
        v.cost (.pair (word w) z) ≤ t.val w.length) := by
  obtain ⟨v,b,_,sound,accept,_⟩ := binary_complete.1.verifier
  let size := linear.subst b
  let total := linear + size + Poly.lit 1
  refine ⟨v,size,total.subst v.bound,sound,?_,?_⟩
  · intro w
    constructor
    · intro yes
      obtain ⟨z,hz,hv⟩ := (accept w).mp yes
      exact ⟨z,Nat.le_trans hz (by unfold size; rw [Poly.val_subst]; exact b.mono (word_le w)),hv⟩
    · rintro ⟨z,_,hv⟩
      exact sound w z hv
  · intro w z hz
    have le : (D.pair (word w) z).size ≤ total.val w.length := by
      have := word_le w
      simp only [total,Poly.val,D.size]
      omega
    rw [Poly.val_subst]
    exact Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (v.cost_bound _) (v.bound.mono le))

#print axioms encoded_bound
#print axioms binary_complete
#print axioms binary_verifier
#print axioms machine_reduction
end TreeTime
