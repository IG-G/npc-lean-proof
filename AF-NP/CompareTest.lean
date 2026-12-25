import CountComplete

/-! Counting exact-length certificates for a uniform Boolean test. -/
namespace Count.Compare
open TreeTime TapeBridge

def TestTime (t : Bits → Bits → Bool) :=
  P (fun x : Bits × Bits => D.pair (word x.1) (word x.2))
    (fun x => D.bit (t x.1 x.2))

/-- Compile the test on the framed input and certificate. The one-bit
output determines acceptance at the clock for their common length. -/
theorem test_sharp {t : Bits → Bits → Bool} (h : TestTime t) (p : Poly) :
    SharpP (fun w => card {z : Fin (p.val w.length) → Bool // t w (List.ofFn z) = true}) := by
  let input (x : Bits × Bits) := frame x.1 x.2
  let out (x : Bits × Bits) := [t x.1 x.2]
  unfold TestTime at h
  have code : P (fun x => word (input x)) (fun x => word (out x)) :=
    (h.pull id unframe).pair (P.const _ .nil)
  obtain ⟨g,write,ok⟩ := write_image input out code
  obtain ⟨S,A,m,q,enc,blank,det,halt,read⟩ := readOutput g write
  refine ⟨S,A,m,p,q,enc,blank,det,halt,fun w => ?_⟩
  have eq (z : Fin (p.val w.length) → Bool) :
      m.accept (m.run (frame w (List.ofFn z)) (fun _ => false)
        (q.val (pairLength w (p.val w.length)))).state = t w (List.ofFn z) := by
    rw [← frame_length w z]
    exact read _ _ (ok (w,List.ofFn z))
  unfold Certs
  simp only [eq]
  exact (size_bits (Lift.Cover.fin (p.val w.length))).part _

/-- Accepting every certificate counts all bit strings, including the
unique empty string when the certificate length is zero. -/
theorem powers_sharp (p : Poly) : SharpP (fun w => 2^(p.val w.length)) := by
  have test : TestTime (fun _ _ => true) := P.const _ (.bit true)
  have size (n : Nat) : card {z : Fin n → Bool // true = true} = 2^n := by
    have all : Size (Fin n → Bool) (2^n) := (size_fin n).arr ⟨GraphSlots.bits,rfl⟩
    exact (all.congr ⟨fun z => ⟨z,rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩).eq
  have eq := funext (fun w : Bits => size (p.val w.length))
  rw [← eq]
  exact test_sharp test p

#print axioms test_sharp
#print axioms powers_sharp
end Count.Compare
