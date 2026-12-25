import Prefix
import CircuitTime

/-! A direct bit-stream representation of the input word used by the
uniform programs. A zero is 10, a one is 1100, and a final 0 ends the
word. Both functions consume and emit a bounded number of bits per step. -/
namespace TreeTime

def packWord : List Bool → List Bool
  | [] => [false]
  | false :: w => true :: false :: packWord w
  | true :: w => true :: true :: false :: false :: packWord w

/-- On an arbitrary string, stop at the first unrecognised block or
terminator. Re-encoding checks whether the entire string was canonical. -/
def unpackWord : List Bool → List Bool
  | true :: false :: w => false :: unpackWord w
  | true :: true :: false :: false :: w => true :: unpackWord w
  | _ => []

theorem packWord_eq (w : List Bool) : packWord w = (word w).bits := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> rw [packWord,ih] <;> rfl

theorem unpack_pack (w : List Bool) : unpackWord (packWord w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> rw [packWord,unpackWord,ih]

theorem unpackWord_eq (w : List Bool) : unpackWord (word w).bits = w := by
  rw [← packWord_eq,unpack_pack]

theorem packWord_length (w : List Bool) :
    2*w.length+1 ≤ (packWord w).length ∧ (packWord w).length ≤ 4*w.length+1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp only [packWord,List.length_cons] <;> omega

theorem unpackWord_length (bits : List Bool) : 2*(unpackWord bits).length ≤ bits.length := by
  induction bits using unpackWord.induct <;> simp only [unpackWord,List.length_cons,
    List.length_nil] <;> omega

theorem word_length (w : List Bool) :
    w.length ≤ (word w).size ∧ (word w).size ≤ 4*w.length+1 := by
  have h := packWord_length w
  rw [packWord_eq,D.bits_length] at h
  omega

theorem word_code_iff (bits : List Bool) :
    packWord (unpackWord bits) = bits ↔ ∃ w, (word w).bits = bits := by
  constructor
  · intro h
    exact ⟨unpackWord bits,(packWord_eq _).symm.trans h⟩
  · rintro ⟨w,rfl⟩
    rw [unpackWord_eq,packWord_eq]

#print axioms packWord_eq
#print axioms unpackWord_eq
#print axioms word_length
#print axioms unpackWord_length
#print axioms word_code_iff
end TreeTime
