import CountClass
import CountQuery
import CountTableau
import CountCertificate
import CountRead

/-!
The two representations of counting functions coincide. All intermediate
maps respect multiplicities, even at time zero and for unused input bits.
-/
namespace Count
open TreeTime TapeBridge
variable {f : FunctionOnWords}

/-- A certificate determines the entire computation and each local
implementation of its constraints. The last choice bit is fixed as well. -/
theorem SharpP.network (h : SharpP f) : NetworkCount f := by
  classical
  obtain ⟨S,A,m,p,q,_,_,_,_,size⟩ := h
  let b (w : Bits) := p.val w.length
  let t (w : Bits) := q.val (pairLength w (b w))
  let g (w : Bits) := queryGrid m w (b w) (t w)
  obtain ⟨block,good⟩ := synth m.ports m.port_all (strict m)
  refine ⟨fun w => (g w).net block,Grid.emit block g (query_uniform m p q),fun w => ?_⟩
  exact (size w).congr ((tableauIso m w (b w) (t w)).trans
    (gridIso (g w) block (strict m) good))

/-- The extra certificate bits up to the common polynomial length are
required to be zero. Every accepting assignment thus occurs just once. -/
theorem NetworkCount.sharp (h : NetworkCount f) : SharpP f := by
  obtain ⟨a,uniform,size⟩ := h
  obtain ⟨p,test,check,bijection⟩ := net_verifier a uniform
  let input (x : Bits × Bits) := frame x.1 x.2
  let out (x : Bits × Bits) := [test x.1 x.2]
  have code : P (fun x => word (input x)) (fun x => word (out x)) :=
    (check.pull id unframe).pair (P.const _ .nil)
  obtain ⟨g,write,ok⟩ := write_image input out code
  obtain ⟨S,A,m,q,enc,blank,det,halt,read⟩ := readOutput g write
  refine ⟨S,A,m,p,q,enc,blank,det,halt,fun w => ?_⟩
  obtain ⟨iso⟩ := bijection w
  have eq (z : Fin (p.val w.length) → Bool) :
      m.accept (m.run (frame w (List.ofFn z)) (fun _ => false)
        (q.val (pairLength w (p.val w.length)))).state = test w (List.ofFn z) := by
    rw [← frame_length w z]
    exact read _ _ (ok (w,List.ofFn z))
  unfold Certs
  simp only [eq]
  exact (size w).congr iso

theorem sharp_iff_network (f : FunctionOnWords) : SharpP f ↔ NetworkCount f :=
  ⟨SharpP.network,NetworkCount.sharp⟩

#print axioms SharpP.network
#print axioms NetworkCount.sharp
#print axioms sharp_iff_network
end Count
