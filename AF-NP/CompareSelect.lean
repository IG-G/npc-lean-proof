import CountComplete

/-! A leading bit selects one of two counting functions. -/
namespace Count.Compare
open TreeTime TapeBridge

theorem prefix_time (b : Bool) : P word (fun w => word (b :: w)) :=
  (P.const word (.bit b)).pair (P.arg word)

/-- Select the network before counting its labellings, so there are no
unused wires from the other network. The empty word gives the value of
the first function on the empty word. -/
theorem select_sharp {f g : FunctionOnWords} (hf : SharpP f) (hg : SharpP g) :
    ∃ h : FunctionOnWords, SharpP h ∧ (∀ w, h (false :: w) = f w) ∧
      (∀ w, h (true :: w) = g w) := by
  obtain ⟨a,ha,sa⟩ := hf.network
  obtain ⟨b,hb,sb⟩ := hg.network
  let h (w : Bits) := if w.headD false then g w.tail else f w.tail
  let net (w : Bits) := if w.headD false then b w.tail else a w.tail
  refine ⟨h, NetworkCount.sharp ⟨net,?_,?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have tag : P word (fun w => D.bit (w.headD false)) :=
      (P.arg word).fst.cast (fun w => by cases w <;> rfl)
    have suffix : P word (fun w => word w.tail) :=
      (P.arg word).snd.cast (fun w => by cases w <;> rfl)
    refine (tag.cond (hb.pull List.tail suffix) (ha.pull List.tail suffix)).cast ?_
    intro w
    unfold net
    split <;> rfl
  · intro w
    unfold h net
    split
    · exact sb w.tail
    · exact sa w.tail

#print axioms prefix_time
#print axioms select_sharp
end Count.Compare
