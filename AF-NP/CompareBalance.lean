import CompareSelect
import CompareShape

/-!
Run one verifier on two tags. Its input length, certificate length and
clock agree on the two words. The resulting tables have the same count
multiplier. Their degrees need not be identified.
-/
namespace Count.Compare
open TreeTime TapeBridge Reduction

def pairOf (a b : Target) : Bits := frame (printed a) (printed b)

/-- A single deterministic polynomial-time machine prints the two genuine
tables. The common positive factor depends only on the source length. -/
theorem balanced {f g : FunctionOnWords} (hf : SharpP f) (hg : SharpP g) :
    ∃ (a b : Bits → Target) (d : Nat → Nat),
      Writes (fun w => pairOf (a w) (b w)) ∧ ∀ w,
        multiplicity (printed (a w)) = f w * (6 * 2^d w.length) ∧
        multiplicity (printed (b w)) = g w * (6 * 2^d w.length) := by
  obtain ⟨h,hh,lo,hi⟩ := select_sharp hf hg
  obtain ⟨net,program,size,shape⟩ := uniform_shape hh
  obtain ⟨t,print,factor⟩ := counted_program net program
  let d (n : Nat) := exponent (net (false :: List.replicate n false))
  have law (tag : Bool) (w : Bits) :
      multiplicity (printed (t (tag :: w))) = h (tag :: w) * (6 * 2^d w.length) := by
    have same : exponent (net (tag :: w)) = d w.length :=
      shape _ _ (by simp)
    rw [factor,(size _).eq,same]
  refine ⟨fun w => t (false :: w),fun w => t (true :: w),d,write_word _ ?_,?_⟩
  · exact frame_time (print.pull (List.cons false) (prefix_time false))
      (print.pull (List.cons true) (prefix_time true))
  · intro w
    rw [law,law,lo,hi]
    exact ⟨rfl,rfl⟩

#print axioms balanced
end Count.Compare
