import WidthPrint
import DeviationTime
import DeviationScale
import Completeness
import BinaryCompleteness
import TapeTotal

/-!
The sublinear-deviation theorem of Section 8 of the decision paper:
hardness survives a sublinear bound on the deviation. For every positive
rational `p / q` the language of tables that lie in the image and satisfy
`deviation ^ q <= degree ^ p` is NP-complete. That integer form is the bound `deviation <= degree ^ (p/q)`
of the paper, with no rational exponent.

Membership is `restricted_np`: the certificate is the one of Section 189
and the extra bound is a test on the input alone, computed by the program
of `DeviationTime.lean`. Hardness is the reduction of Section 178 run at
the raised parameter `(3 m) ^ q`: `print_scaled` prints its table by one
fixed program, `scaled_correct` keeps the equivalence and `scaled_small`
bounds the deviation of the printed table, which `target_deviation`
identifies with the number of black points. Raising the degree from the
first power to `p >= 1` only weakens the bound.

`restricted_np_complete` states both halves in the one-tape model of
Section 2, in the every-branch formulation of `TapeTotal.lean`.
-/
namespace TreeTime
open Reduction
variable {X : Type} {e : X → D}

/-- Image membership under a bound on the deviation is in NP. -/
theorem restricted_np (p q : Nat) : NP D.table (Restricted p q) := by
  have np := NP.restrict (t := fun c => decide (Within p q c)) table_np
    (P.within_time p q (fun c => c) (P.arg D.table))
  obtain ⟨f, hf, ok⟩ := np
  refine ⟨f, hf, fun c => ?_⟩
  rw [← ok c]
  exact ⟨fun h => ⟨h.1, decide_eq_true h.2⟩, fun h => ⟨h.1, of_decide_eq_true h.2⟩⟩

namespace ChartInput

/-- The rescaled chart of `DeviationScale.lean` is the one the widened
input prints. -/
theorem widen_chart (z : ChartInput) (s : Nat) :
    (z.widen s).chart = Reduction.scaled z.H z.J z.parts z.l s z.pos := rfl

end ChartInput

/-- The printed rescaled table: the equivalence of Section 178 at the
raised parameter, and the bound on the deviation of the printed table. -/
theorem widen_target_spec (z : ChartInput) (d : DecidableEq z.I) (s : Nat) (hs : 0 < s)
    (bound : ∀ i, z.parts i < z.l.xs.length) (h : Lift.Full z.H.f) :
    ((∃ x : Lift.Perm z.I, (∀ i, z.parts (x.f i) = z.parts i) ∧
        ∀ i, z.J.f i = x.f (x.f (z.H.f (x.f i)))) ↔
      Member (tableEntries (z.widen s).target)) ∧
      Within 1 s (tableEntries (z.widen s).target) := by
  have eq := (z.widen s).target_eq d
  constructor
  · rw [member_print (z.widen s).target, eq]
    exact @scaled_correct z.I d z.H z.J z.parts z.l z.a s hs z.pos bound h z.full
  · have len : (tableEntries (z.widen s).target).length ^ 1 =
        ((z.widen s).chart.cover z.l).xs.length := by
      rw [Nat.pow_one, tableEntries_length, eq]
      rfl
    have dev : deviation (tableEntries (z.widen s).target) =
        (((z.widen s).chart.cover z.l).xs.filter (z.widen s).chart.isBlack).length := by
      rw [eq]
      exact target_deviation d (z.widen s).chart z.l z.a z.full _
    show deviation (tableEntries (z.widen s).target) ^ s ≤
      (tableEntries (z.widen s).target).length ^ 1
    rw [dev, len]
    exact scaled_small z.H z.J z.parts z.l s z.pos

/-- The scaled reduction from graph colourability. The output is one table
whose deviation is bounded by the `s`-th root of its degree. -/
theorem graph_reduction_scaled (s : Nat) (hs : 0 < s) (a : X → Graph)
    (h : P e (fun x => (a x).code)) :
    ∃ t : X → Target, P e (fun x => D.table (tableEntries (t x))) ∧
      ∀ x, (GraphSlots.Colourable (a x).g ↔ Member (tableEntries (t x))) ∧
        Within 1 s (tableEntries (t x)) := by
  classical
  obtain ⟨w, hw⟩ := wiring_time a h
  obtain ⟨k, hk⟩ := chart_time a w h hw
  let z (x : X) := (a x).chart (w x) (k x)
  refine ⟨fun x => ((z x).widen s).target, print_scaled s z hk, fun x => ?_⟩
  have spec := widen_target_spec (z x) (fun p q => Classical.propDecidable (p = q)) s hs
    (GraphSlots.number_lt _ GraphSlots.part) (w x).full.1
  exact ⟨Iff.trans ((w x).correct (z x).l) spec.1, spec.2⟩

/-- Many-one hardness of the restricted language, in the uniform model.
The exponent is the rational `p / q`: the reduction is run at the
parameter `(3 m) ^ q`, whose output has deviation at most the `q`-th root
of the degree, and raising the degree to `p >= 1` only weakens the
bound. -/
theorem restricted_hard (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    Hard D.table (Restricted p q) := by
  intro A src lang np
  obtain ⟨f, h, ok⟩ := (NP_iff _ _).mp np
  obtain ⟨a, ha, iff⟩ := graph_time f h
  obtain ⟨t, ht, corr⟩ := graph_reduction_scaled q hq a ha
  refine ⟨fun x => tableEntries (t x), ht, fun x => ?_⟩
  have pos : 0 < (tableEntries (t x)).length := by
    rw [tableEntries_length]; exact (t x).positive
  have small : Within p q (tableEntries (t x)) :=
    Nat.le_trans (corr x).2 (Nat.pow_le_pow_right pos hp)
  exact ⟨fun yes => ⟨((iff x).trans (corr x).1).mp ((ok x).mp yes), small⟩,
    fun yes => (ok x).mpr (((iff x).trans (corr x).1).mpr yes.1)⟩

theorem restricted_complete (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    NPComplete D.table (Restricted p q) :=
  ⟨restricted_np p q, restricted_hard p q hp hq⟩

/-- The same language on bit strings. -/
def RestrictedProblem (p q : Nat) (w : List Bool) :=
  ∃ c, Binary.parse w = some c ∧ Restricted p q c

private theorem member_small {c : List Nat} (h : Member c) : ∀ i ∈ c, i < c.length := by
  obtain ⟨r, back, ok⟩ := (member_iff c).mp h
  exact (rows_bounded ok).2.2.2.2

theorem restricted_to_table (p q : Nat) :
    ManyOne word (RestrictedProblem p q) D.table (Restricted p q) := by
  refine ⟨Binary.decode, Binary.decode_time, fun w => ?_⟩
  constructor
  · rintro ⟨c, read, mem, small⟩
    have eq : Binary.decode w = c := Binary.decode_parse read (member_small mem)
    rw [eq]
    exact ⟨mem, small⟩
  · rintro ⟨mem, small⟩
    obtain ⟨c, read, hc⟩ := (Binary.language w).mp mem
    have eq : Binary.decode w = c := Binary.decode_parse read (member_small hc)
    rw [eq] at small
    exact ⟨c, read, hc, small⟩

theorem restricted_to_bits (p q : Nat) :
    ManyOne D.table (Restricted p q) word (RestrictedProblem p q) := by
  refine ⟨Binary.encode, Binary.encode_time, fun c => ?_⟩
  constructor
  · rintro ⟨mem, small⟩
    exact ⟨c, Binary.parse_encode c, mem, small⟩
  · rintro ⟨c', read, mem, small⟩
    rw [Binary.parse_encode c] at read
    obtain rfl := Option.some.inj read
    exact ⟨mem, small⟩

theorem restricted_word_complete (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    NPComplete word (RestrictedProblem p q) :=
  ⟨(restricted_to_table p q).pullback (restricted_np p q),
    fun d L h => (restricted_hard p q hp hq d L h).trans (restricted_to_bits p q)⟩

namespace TapeBridge

/-- Completeness of the restricted language in the clocked one-tape model. -/
theorem restricted_tape_complete (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    Complete (RestrictedProblem p q) := by
  refine ⟨(recognized_iff selection_compiler _).mpr (restricted_word_complete p q hp hq).1,
    fun L h => reduction_of_compiler word_compiler ?_⟩
  exact (bit_many_one_iff L _).mpr
    ((restricted_word_complete p q hp hq).2 word L (of_tape h))

/-- The theorem of Section 8: for every positive rational `p / q`, image
membership restricted to tables whose deviation is at most the `p / q`-th
power of the degree is NP-complete in the every-branch one-tape model.
Both halves refer to the same model; reductions are deterministic and
leave only the answer word on the tape. -/
theorem restricted_np_complete (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    Decides (RestrictedProblem p q) ∧
      ∀ L, Decides L → ∃ f, Writes f ∧ ∀ w, L w ↔ RestrictedProblem p q (f w) :=
  ⟨(decides_iff_clocked _).mpr (restricted_tape_complete p q hp hq).1,
    fun L h => (restricted_tape_complete p q hp hq).2 L h.recognized⟩

#print axioms restricted_tape_complete
#print axioms restricted_np_complete
end TapeBridge

#print axioms restricted_np
#print axioms widen_target_spec
#print axioms graph_reduction_scaled
#print axioms restricted_hard
#print axioms restricted_complete
#print axioms restricted_word_complete
end TreeTime
