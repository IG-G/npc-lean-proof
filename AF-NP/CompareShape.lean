import CountComplete

/-!
The network for a fixed verifier has the same number of wires and gates
on all words of a given length. The word affects the input probes, while
the lists counted by the exponent depend only on the certificate length
and the time bound.
-/
namespace Count.Compare
open TreeTime TapeBridge

/-- In the count-preserving tableau construction even unread certificate
bits receive wires. Equal input lengths therefore give the same multiplier. -/
theorem uniform_shape {f : FunctionOnWords} (h : SharpP f) :
    ∃ a : Bits → Net, P word (fun w => (a w).code) ∧
      (∀ w, Size (Labellings (a w)) (f w)) ∧
      ∀ x y : Bits, x.length = y.length → exponent (a x) = exponent (a y) := by
  classical
  obtain ⟨S,A,m,p,q,_,_,_,_,size⟩ := h
  let b (w : Bits) := p.val w.length
  let t (w : Bits) := q.val (pairLength w (b w))
  let g (w : Bits) := queryGrid m w (b w) (t w)
  obtain ⟨block,good⟩ := synth m.ports m.port_all (strict m)
  refine ⟨fun w => (g w).net block,Grid.emit block g (query_uniform m p q),?_,?_⟩
  · intro w
    exact (size w).congr ((tableauIso m w (b w) (t w)).trans
      (gridIso (g w) block (strict m) good))
  · intro x y len
    have hb : b x = b y := congrArg p.val len
    have ht : t x = t y := by
      unfold t
      rw [pair_length,pair_length,hb,len]
    dsimp only [g]
    rw [hb,ht]
    rfl

#print axioms uniform_shape
end Count.Compare
