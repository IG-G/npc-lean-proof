import CountTarget

/-!
The unrestricted count is #P-complete under polynomial-time metric
reductions. The preprocessing machine prints a genuine permutation on
every input. The postprocessing machine works on arbitrary binary counts.
-/
namespace Count
open TreeTime TapeBridge Reduction

theorem printing (a : Graph) (w : GraphSlots.Wiring a.g)
    (k : Key (GraphSlots.Site w.short)) :
    (a.chart w k).target = target a.l w := by
  classical
  let T (d : DecidableEq (GraphSlots.Site w.short)) : Target :=
    let z := a.chart w k
    ⟨(z.chart.cover z.l).xs.length,
      List.length_pos_of_mem ((z.chart.cover z.l).all (.A z.a)),
      @Lift.Chart.output z.I d z.chart z.l z.a z.full⟩
  exact congrArg T (Subsingleton.elim _ _)

def printed (t : Target) := Binary.encode (tableEntries t)

/-- The factor holds for the particular wiring emitted by the uniform
program. No equality with the separate decision compiler is needed. -/
theorem counted_program (a : Bits → Net) (h : P word (fun w => (a w).code)) :
    ∃ t : Bits → Target, P word (fun w => word (printed (t w))) ∧ ∀ w,
      multiplicity (printed (t w)) = card (Labellings (a w)) * (6 * 2^exponent (a w)) := by
  let c (w) := formula (a w)
  let g (w) := (c w).graph
  have gen : P word (fun w => (g w).code) :=
    (CNF.graph_uniform c).pull id (formula_time a h)
  obtain ⟨u,hu⟩ := wiring_time g gen
  obtain ⟨k,hk⟩ := chart_time g u gen hu
  let z (w) := (g w).chart (u w) (k w)
  let t (w) := (z w).target
  have print := print_time z hk
  refine ⟨t,Binary.encode_time.pull (fun w => tableEntries (t w)) print,?_⟩
  intro w
  have ht : t w = target (g w).l (u w) := printing (g w) (u w) (k w)
  rw [ht,printed,multiplicity,Binary.parse_encode]
  exact (table_factor (a w) (u w)).eq

theorem counted_table (a : Bits → Net) (h : P word (fun w => (a w).code)) :
    ∃ t : Bits → Target, Writes (fun w => printed (t w)) ∧ ∀ w,
      multiplicity (printed (t w)) = card (Labellings (a w)) * (6 * 2^exponent (a w)) := by
  obtain ⟨t,program,correct⟩ := counted_program a h
  exact ⟨t,write_word _ program,correct⟩

theorem exponent_time (a : Bits → Net) (h : P word (fun w => (a w).code)) :
    P word (fun w => D.num (exponent (a w))) := by
  have v : P word (fun w => D.num (a w).wires.xs.length) :=
    (P.length (xs := fun w => (a w).wires.xs.map (a w).wkey.code) h.fst).cast
      (fun _ => by rw [List.length_map])
  have g : P word (fun w => D.num (a w).gates.xs.length) :=
    (P.length (xs := fun w => (a w).gates.xs.map
      (fun i => D.pair ((a w).gkey i) ((a w).row i))) h.snd).cast
      (fun _ => by rw [List.length_map])
  exact plus (plus (P.const word (.num 3)) (times (P.const word (.num 2)) v))
    (times (P.const word (.num 30)) g)

theorem postprocessing (d : Bits → Nat) (h : P word (fun w => D.num (d w))) :
    ∃ post, Writes post ∧ ∀ w k, post (frame w (bits k)) = bits (k / (6 * 2^d w)) := by
  let input (x : Bits × Nat) := frame x.1 (bits x.2)
  let ans (x : Bits × Nat) := bits (x.2 / (6 * 2^d x.1))
  have p := unframe.pull (fun x : Bits × Nat => (x.1,bits x.2))
    (P.arg (fun x => word (input x)))
  have out : P (fun x => word (input x)) (fun x => word (ans x)) :=
    divide_time (a := Prod.snd) (d := fun x => d x.1) p.snd (h.pull Prod.fst p.fst)
  obtain ⟨post,write,ok⟩ := write_image input ans out
  exact ⟨post,write,fun w k => ok (w,k)⟩

/-- A stronger reduction law. The preprocessor always writes a canonical
table and the correction is a single exact division on oracle answers. -/
theorem exact_reduction {f : FunctionOnWords} (h : SharpP f) :
    ∃ (t : Bits → Target) (d : Bits → Nat) (post : Bits → Bits),
      Writes (fun w => printed (t w)) ∧ Writes post ∧
      (∀ w k, post (frame w (bits k)) = bits (k / (6 * 2^d w))) ∧
      ∀ w, multiplicity (printed (t w)) = f w * (6 * 2^d w) := by
  obtain ⟨a,gen,size⟩ := h.network
  obtain ⟨t,pre,factor⟩ := counted_table a gen
  obtain ⟨post,write,ok⟩ := postprocessing _ (exponent_time a gen)
  exact ⟨t,fun w => exponent (a w),post,pre,write,ok,fun w => by rw [factor,(size w).eq]⟩

theorem hardness (f : FunctionOnWords) (h : SharpP f) : Metric f multiplicity := by
  obtain ⟨t,d,post,pre,write,ok,factor⟩ := exact_reduction h
  refine ⟨_,post,pre,write,fun w => ?_⟩
  have pos : 0 < 6 * 2^d w := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  rw [ok,factor,Nat.mul_div_cancel _ pos]

theorem unrestricted_sharpP_complete : SharpPComplete multiplicity :=
  ⟨membership,hardness⟩

#print axioms counted_program
#print axioms counted_table
#print axioms exponent_time
#print axioms postprocessing
#print axioms exact_reduction
#print axioms hardness
#print axioms unrestricted_sharpP_complete
end Count
