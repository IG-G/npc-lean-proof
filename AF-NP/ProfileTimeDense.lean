import ProfileTimeInput
import ProfileTimeTwo

/-! A total one-tape transducer prints all three outputs on binary words.
The input includes one parity bit followed by the dense list encoding. -/
namespace Count.Profile
open TreeTime TapeBridge

def resultWord (t : Reduction.Target) (A B : Nat) :=
  frame (printed t) (frame (bits A) (bits B))

namespace Emit
variable {X : Type} {e : X → TreeTime.D}

private theorem factor_bits (n : Nat) :
    bits (6*2^n) = List.replicate n false ++ bits 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let k := 6*2^n
    have pos : 0 < k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    rw [Nat.pow_succ,← Nat.mul_assoc,bits,ite_eq_right (show k*2 ≠ 0 by omega),
      List.replicate_succ,List.cons_append]
    change decide (k*2%2 = 1) :: bits (k*2/2) = _
    rw [show decide (k*2%2 = 1) = false by simp,show k*2/2 = k by omega]
    exact congrArg (List.cons false) ih

theorem factor_time {n : X → Nat} (h : P e (fun x => D.num (n x))) :
    P e (fun x => word (bits (6*2^(n x)))) := by
  have z : P e (fun x => D.list ((List.replicate (n x) false).map D.bit)) :=
    h.cast (fun x => by rw [List.map_replicate]; rfl)
  exact (z.append (b := fun _ => (bits 6).map D.bit) (P.const e (word (bits 6)))).cast
    (fun x => by rw [factor_bits,word,List.map_append])

theorem triple (a : X → Net) (L : ∀ x, List (a x).V)
    (ha : P e (fun x => (a x).code)) (hL : P e (fun x => (a x).wkey.pack (L x))) (p : Fin 2) :
    ∃ (t : X → Reduction.Target) (B : X → Nat),
      P e (fun x => word (resultWord (t x) (multiplier (a x) (L x)) (B x))) ∧
      ∀ x, (t x).degree ≤ degreeCap (markCount (a x) (L x)) ∧
        0 < B x ∧ B x % 2 = p.val ∧ 2 * (B x + (L x).length) < (t x).degree ∧
        Shifted (t x) (multiplier (a x) (L x)) (B x) (counts (a x) (L x)) := by
  obtain ⟨t,B,ht,hB,hE,hs⟩ := construct_bound a L ha hL p
  exact ⟨t,B,frame_time (table_time t ht).1 (frame_time (factor_time hE) (bits_time B hB)),hs⟩

end Emit

theorem marked_transducer {X : Type} (src : X → Bits) (a : X → Net)
    (L : ∀ x, List (a x).V)
    (ha : P (fun x => word (src x)) (fun x => (a x).code))
    (hL : P (fun x => word (src x)) (fun x => (a x).wkey.pack (L x))) :
    ∃ out, Writes out ∧ ∀ x (p : Bool), ∃ (t : Reduction.Target) (B : Nat),
      out (p :: src x) = resultWord t (multiplier (a x) (L x)) B ∧
      t.degree ≤ degreeCap (markCount (a x) (L x)) ∧
      0 < B ∧ B % 2 = p.toNat ∧ 2 * (B + (L x).length) < t.degree ∧
      Shifted t (multiplier (a x) (L x)) B (counts (a x) (L x)) := by
  obtain ⟨t,B,h,ok⟩ := Emit.triple a L ha hL 0
  obtain ⟨u,F,k,other⟩ := Emit.triple a L ha hL 1
  let pre (x : Bool × X) := x.1 :: src x.2
  let post (x : Bool × X) := if x.1 then resultWord (u x.2) (multiplier (a x.2) (L x.2)) (F x.2)
    else resultWord (t x.2) (multiplier (a x.2) (L x.2)) (B x.2)
  have time : P (fun x => word (pre x)) (fun x => word (post x)) := by
    have inp := P.arg (fun x => word (pre x))
    have bit : P (fun x => word (pre x)) (fun x => D.bit x.1) := inp.fst
    exact (bit.cond (k.pull Prod.snd inp.snd) (h.pull Prod.snd inp.snd)).cast
      (fun x => by rcases x with ⟨_|_,x⟩ <;> rfl)
  obtain ⟨out,hout,eq⟩ := write_image pre post time
  refine ⟨out,hout,fun x p => ?_⟩
  cases p
  · exact ⟨t x,B x,eq (false,x),ok x⟩
  · exact ⟨u x,F x,eq (true,x),other x⟩

theorem dense_transducer :
    ∃ out, Writes out ∧ ∀ (Q : List Nat) (p : Bool), ∃ (t : Reduction.Target) (B : Nat),
      out (p :: Digits.denseWord Q) = resultWord t (6*2^power Q) B ∧
      power Q ≤ 161 + 632*binaryLength Q ∧
      t.degree ≤ degreeCap (96 + 380*binaryLength Q) ∧
      0 < B ∧ B % 2 = p.toNat ∧ 2 * (B + Q.length) < t.degree ∧
      ∀ j, Size (Plain.Exact t.positive t.table.f j)
        (if j < B then 0 else (6*2^power Q) * (Q[j-B]?).getD 0) := by
  obtain ⟨out,h,ok⟩ := marked_transducer Digits.denseWord binaryNet binaryMarks
    (Digits.network_time.pull id Digits.input_time) (Digits.marks_time.pull id Digits.input_time)
  refine ⟨out,h,fun Q p => ?_⟩
  obtain ⟨t,B,eq,le,pos,par,room,hs⟩ := ok Q p
  rw [(binary_size Q).2.2] at room
  have hist : counts (binaryNet Q) (binaryMarks Q) = fun j => (Q[j]?).getD 0 :=
    funext (binary_histogram Q)
  rw [hist] at hs
  refine ⟨t,B,eq,(dense_bounds Q).2,Nat.le_trans le (degreeCap_mono (dense_bounds Q).1),
    pos,par,room,fun j => ?_⟩
  change Shifted t (6*2^power Q) B (fun j => (Q[j]?).getD 0) at hs
  rw [← hs.at_index]
  exact Plain.exact_size t j

#print axioms marked_transducer
#print axioms dense_transducer
end Count.Profile
