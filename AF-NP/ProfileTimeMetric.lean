import ProfileTimeDivide
import ProfileMemberDefs

/-! Exact single-query metric reductions. The sign bit precedes a canonical
little-endian magnitude. Only zero has empty magnitude and its sign is false. -/
namespace Count.Profile
open TreeTime TapeBridge

def signedBits (z : Int) : Bits := decide (z < 0) :: bits z.natAbs

theorem signedBits_inj : Function.Injective signedBits := by
  intro i j h
  obtain ⟨s,m⟩ := List.cons.inj h
  have := bits_inj m
  have := decide_eq_decide.mp s
  omega

def SignedMetric (f g : Bits → Int) : Prop :=
  ∃ pre post : Bits → Bits, Writes pre ∧ Writes post ∧
    ∀ w, post (frame w (signedBits (g (pre w)))) = signedBits (f w)

def GapPComplete (g : Bits → Int) : Prop :=
  Compare.GapP g ∧ ∀ f, Compare.GapP f → SignedMetric f g

namespace Emit

def scale (d b E U V : Nat) := (6*2^E)*d^U*b^V

theorem scale_pos {d b : Nat} (hd : 0 < d) (hb : 0 < b) (E U V : Nat) :
    0 < scale d b E U V :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    (Nat.pow_pos hd)) (Nat.pow_pos hb)

variable {E U V : Bits → Nat} {b d : Nat}

private theorem separate (answer : Bits → Bits) :
    P (fun w => word (frame w (answer w))) (fun w => D.pair (word w) (word (answer w))) :=
  unframe.pull (fun w => (w,answer w)) (P.arg _)

private theorem shrink {e : Bits → TreeTime.D} {a f : Bits → Nat}
    (hd : 0 < d) (hb : 0 < b) (hw : P e word)
    (hE : P word (fun w => D.num (E w))) (hU : P word (fun w => D.num (U w)))
    (hV : P word (fun w => D.num (V w))) (h : P e (fun w => word (bits (a w))))
    (eq : ∀ w, a w = scale d b (E w) (U w) (V w) * f w) :
    P e (fun w => word (bits (f w))) := by
  have h₀ := divide_time h (hE.pull id hw)
  have h₁ := Fixed.power hd h₀ (hU.pull id hw)
  refine (Fixed.power hb h₁ (hV.pull id hw)).cast ?_
  intro w
  simp only [id_eq,Nat.div_div_eq_div_mul,eq]
  exact congrArg (word ∘ bits) (Nat.mul_div_cancel_left (f w) (scale_pos hd hb (E w) (U w) (V w)))

theorem natural_metric {f g : FunctionOnWords} {q : Bits → Bits}
    (hd : 0 < d) (hb : 0 < b)
    (hq : P word (fun w => word (q w))) (hE : P word (fun w => D.num (E w)))
    (hU : P word (fun w => D.num (U w))) (hV : P word (fun w => D.num (V w)))
    (eq : ∀ w, g (q w) = scale d b (E w) (U w) (V w) * f w) :
    Metric f g := by
  have hs := separate (fun w => bits (g (q w)))
  obtain ⟨post,hp,h⟩ := write_image (fun w => frame w (bits (g (q w)))) (fun w => bits (f w))
    (shrink hd hb hs.fst hE hU hV hs.snd eq)
  exact ⟨q,post,write_word q hq,hp,h⟩

theorem signed_metric {f g : Bits → Int} {q : Bits → Bits}
    (hd : 0 < d) (hb : 0 < b)
    (hq : P word (fun w => word (q w))) (hE : P word (fun w => D.num (E w)))
    (hU : P word (fun w => D.num (U w))) (hV : P word (fun w => D.num (V w)))
    (eq : ∀ w, g (q w) = (scale d b (E w) (U w) (V w) : Int) * f w) :
    SignedMetric f g := by
  have hs := separate (fun w => signedBits (g (q w)))
  have mag := shrink (a := fun w => (g (q w)).natAbs) (f := fun w => (f w).natAbs)
    hd hb hs.fst hE hU hV hs.snd.snd (fun w => by rw [eq,Int.natAbs_mul,Int.natAbs_natCast])
  have sign (w : Bits) : g (q w) < 0 ↔ f w < 0 := by
    have pos : 0 < (scale d b (E w) (U w) (V w) : Int) := by
      have := scale_pos hd hb (E w) (U w) (V w); omega
    rw [eq]
    simpa using (Int.mul_lt_mul_left (b := f w) (c := 0) pos)
  obtain ⟨post,hp,h⟩ := write_image (fun w => frame w (signedBits (g (q w))))
    (fun w => signedBits (f w)) ((hs.snd.fst.pair mag).cast (fun w => by
      change D.pair (.bit (decide (g (q w) < 0))) _ = _
      rw [decide_eq_decide.mpr (sign w)]; rfl))
  exact ⟨q,post,write_word q hq,hp,h⟩

#print axioms natural_metric
#print axioms signed_metric
end Emit
end Count.Profile
