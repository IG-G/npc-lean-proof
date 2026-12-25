import StackBridge
import StackCopy
import StackSelect

/-!
Run a reduction on ordinary bit strings, then construct the recognizer
using a deterministic generator, nondeterministic selection and a
deterministic verifier. The selector is the only source of choices.
-/
namespace TreeTime.Stack

/-- An execution shifted by one register can be projected back exactly.
The untouched top register carries the input of the verifier. -/
theorem Exec.unshift {c : Cmd} {x : Bits} {s t : Store} {n : Nat}
    (h : Exec c.shift (x ::: s) t n) : ∃ u, t = x ::: u ∧ Exec c s u n := by
  generalize eq : c.shift = d at h
  generalize es : x ::: s = r at h
  induction h generalizing c s with
  | skip =>
    cases c <;> cases eq
    exact ⟨s,es.symm,.skip _⟩
  | push =>
    cases c <;> cases eq
    subst_vars
    exact ⟨_,put_succ _ _ _ _,.push _ _ _⟩
  | pop =>
    cases c <;> cases eq
    subst_vars
    exact ⟨_,put_succ _ _ _ _,.pop _ _⟩
  | seq _ _ ih jh =>
    cases c <;> cases eq
    obtain ⟨u,eu,left⟩ := ih rfl es
    obtain ⟨v,ev,right⟩ := jh rfl eu.symm
    exact ⟨v,ev,.seq left right⟩
  | yes e _ ih =>
    cases c <;> cases eq
    obtain ⟨u,eu,r⟩ := ih rfl es
    rw [← es] at e
    exact ⟨u,eu,.yes e r⟩
  | no e _ ih =>
    cases c <;> cases eq
    obtain ⟨u,eu,r⟩ := ih rfl es
    rw [← es] at e
    exact ⟨u,eu,.no e r⟩
  | done e =>
    cases c <;> cases eq
    rw [← es] at e
    exact ⟨s,es.symm,.done e⟩
  | more e _ _ ih jh =>
    cases c with
    | loop i o a =>
      cases eq
      obtain ⟨u,eu,left⟩ := ih rfl es
      obtain ⟨v,ev,right⟩ := jh (c := .loop i _ a) rfl eu.symm
      rw [← es] at e
      exact ⟨v,ev,.more e left right⟩
    | _ => cases eq
  | left _ ih =>
    cases c <;> cases eq
    obtain ⟨u,eu,r⟩ := ih rfl es
    exact ⟨u,eu,.left r⟩
  | right _ ih =>
    cases c <;> cases eq
    obtain ⟨u,eu,r⟩ := ih rfl es
    exact ⟨u,eu,.right r⟩

private theorem eval_size (p : Prog) (d : D) : (p.eval d).size ≤ p.bound.val d.size :=
  Nat.le_trans (Nat.le_add_left _ _) (p.cost_bound d)

theorem word_code (h : ∀ p : Prog, Built p) : WordCode := by
  intro p
  obtain ⟨c,b,det,run⟩ := h p
  refine ⟨packCmd ;; c ;; unpackCmd,
    Poly.lit 32 * Poly.X + linear.subst b + Poly.lit 32 * linear.subst p.bound + Poly.lit 32,
    ⟨packCmd_det,det,unpackCmd_det⟩,?_⟩
  intro w
  have pack := packCmd_run w empty
  have unpack := unpackCmd_run (p.eval (word w)).bits empty
  simp only [cons_empty,packWord_eq,D.bits_length] at pack unpack
  have work := b.mono (word_le w)
  have size := Nat.le_trans (eval_size p (word w)) (p.bound.mono (word_le w))
  simp only [translate,packWord_eq,BitRun.value,Poly.val_add,Poly.val_mul,Poly.val_subst]
  refine (pack.seq ((run (word w)).seq unpack)).mono ?_
  simp only [Poly.val]
  omega

private def prepare (c : Cmd) := packCmd ;; clone 0 1 2 3 ;; c.shift

private theorem prepare_det {c : Cmd} (det : c.Det) : (prepare c).Det :=
  ⟨packCmd_det,clone_det ..,det.shift⟩

private theorem prepare_run {c : Cmd} {w : Bits} {y : D} {n : Nat}
    (gen : Run c ((word w).bits ::: empty) (y.bits ::: empty) n) :
    Run (prepare c) (w ::: empty) ((word w).bits ::: y.bits ::: empty)
      (32 * w.length + 13 * (word w).size + n + 19) := by
  have pack := packCmd_run w empty
  have dup := dup_run (word w).bits
  simp only [cons_empty,packWord_eq,D.bits_length] at pack dup
  exact (pack.seq (dup.seq (gen.shift _))).mono (by omega)

private def testTrue : Cmd := .push 1 false ;; .push 1 false ;; .push 1 true ;; eqCmd

private theorem testTrue_run (y : D) :
    Run testTrue (y.bits ::: empty) ((D.bit (decide (y = D.bit true))).bits ::: empty)
      (16 * y.size + 67) := by
  have a := Run.push 1 false (y.bits ::: [] ::: empty)
  have b := Run.push 1 false (y.bits ::: [false] ::: empty)
  have d := Run.push 1 true (y.bits ::: [false,false] ::: empty)
  have eq := eqCmd_run y.bits (D.bit true).bits empty
  simp only [cons_succ,cons_zero,put_succ,put_zero] at a b d
  rw [cons_empty] at a
  simp only [D.bits_inj.eq_iff,cons_empty,D.bits_length] at eq
  refine Run.mono (a.seq (b.seq (d.seq eq))) ?_
  simp only [D.bit,D.size]
  omega

private def report (c : Cmd) := join ;; c ;; testTrue

private theorem report_det {c : Cmd} (det : c.Det) : (report c).Det :=
  ⟨join_det,det,trivial,trivial,trivial,eqCmd_det⟩

private theorem report_run {c : Cmd} {x y r : D} {n : Nat}
    (ver : Run c ((D.pair x y).bits ::: empty) (r.bits ::: empty) n) :
    Run (report c) (x.bits ::: y.bits ::: empty)
      ((D.bit (decide (r = D.bit true))).bits ::: empty)
      (16 * (x.size + y.size) + n + 16 * r.size + 72) := by
  exact ((join_run x y).seq (ver.seq (testTrue_run r))).mono (by omega)

private theorem testTrue_spec (r : D) :
    (((D.bit (decide (r = D.bit true))).bits ::: empty) 0).head? = some true ↔ r = D.bit true := by
  by_cases h : r = D.bit true
  · subst r
    decide
  · rw [decide_eq_false h]
    exact ⟨by intro eq; contradiction, fun e => (h e).elim⟩

private def selectCmd (a b : Cmd) := prepare a ;; filterCmd.shift ;; report b

private theorem selector_run (g : Prog) (w : Bits) (z : Nat → Bool) :
    Run filterCmd.shift ((word w).bits ::: (g.eval (word w)).bits ::: empty)
      ((word w).bits ::: (TapeBridge.certificate g w z).bits ::: empty)
      (10 * (g.eval (word w)).size + 4) := by
  simpa only [D.list_items,TapeBridge.certificate] using
    (filterCmd_run_linear (g.eval (word w)).items z).shift (word w).bits

private theorem selector_sound (g : Prog) (w : Bits) {t : Store} {n : Nat}
    (h : Exec filterCmd.shift ((word w).bits ::: (g.eval (word w)).bits ::: empty) t n) :
    ∃ z, t = ((word w).bits ::: (TapeBridge.certificate g w z).bits ::: empty) := by
  obtain ⟨u,rfl,scan⟩ := h.unshift
  have raw : Exec filterCmd ((D.list (g.eval (word w)).items).bits ::: empty) u n := by
    simpa only [D.list_items] using scan
  obtain ⟨z,rfl⟩ := filterCmd_sound raw
  exact ⟨z,rfl⟩

/-- The same polynomial pays for every branch. The verifier input
consists of the original word and a sublist of the generated names. -/
theorem selection_total (h : ∀ p : Prog, Built p) : TotalSelectionCode := by
  intro g v
  obtain ⟨a,p,adet,gen⟩ := h g
  obtain ⟨b,q,bdet,ver⟩ := h v
  let out := linear.subst g.bound
  let arg := linear + out + Poly.lit 1
  let prepTime := Poly.lit 32 * Poly.X + Poly.lit 13 * linear + linear.subst p + Poly.lit 19
  let scanTime := Poly.lit 10 * out + Poly.lit 4
  let reportTime := Poly.lit 16 * (linear + out) + arg.subst q +
    Poly.lit 16 * arg.subst v.bound + Poly.lit 72
  have bound (w : Bits) : (g.eval (word w)).size ≤ out.val w.length := by
    rw [show out = linear.subst g.bound from rfl,Poly.val_subst]
    exact Nat.le_trans (eval_size g (word w)) (g.bound.mono (word_le w))
  have start (w : Bits) : Run (prepare a) (w ::: empty)
      ((word w).bits ::: (g.eval (word w)).bits ::: empty) (prepTime.val w.length) := by
    refine (prepare_run (gen (word w))).mono ?_
    have hw := word_le w
    have hp := p.mono hw
    simp only [prepTime,Poly.val_subst,Poly.val]
    omega
  have scan (w : Bits) : 10 * (g.eval (word w)).size + 4 ≤ scanTime.val w.length := by
    have hg := bound w
    simp only [scanTime,Poly.val]
    omega
  have result (w : Bits) (z : Nat → Bool) : Run (report b)
      ((word w).bits ::: (TapeBridge.certificate g w z).bits ::: empty)
      ((D.bit (decide (v.eval (.pair (word w) (TapeBridge.certificate g w z)) =
        D.bit true))).bits ::: empty) (reportTime.val w.length) := by
    let x := D.pair (word w) (TapeBridge.certificate g w z)
    refine (report_run (ver x)).mono ?_
    have hw := word_le w
    have hg := bound w
    have small : (TapeBridge.certificate g w z).size ≤ (g.eval (word w)).size := by
      simpa only [TapeBridge.certificate,D.list_items] using
        TapeBridge.select_size (g.eval (word w)).items z
    have hx : x.size ≤ arg.val w.length := by
      simp only [x,D.size,arg,Poly.val]
      omega
    have hq := q.mono hx
    have hv := Nat.le_trans (eval_size v x) (v.bound.mono hx)
    simp only [reportTime,Poly.val_subst,Poly.val]
    omega
  refine ⟨selectCmd a b,prepTime + (scanTime + reportTime),?_,?_,?_⟩
  · intro w t n exec bit
    cases exec with
    | seq first rest =>
      rw [← (start w).unique (prepare_det adet) first] at rest
      cases rest with
      | seq read endRun =>
        obtain ⟨z,rfl⟩ := selector_sound g w read
        rw [← (result w z).unique (report_det bdet) endRun] at bit
        exact ⟨z,(TapeBridge.branch_correct g v w z).mpr ((testTrue_spec _).mp bit)⟩
  · intro w z yes
    have read := (selector_run g w z).mono (scan w)
    exact ⟨_,(start w).seq (read.seq (result w z)),
      (testTrue_spec _).mpr ((TapeBridge.branch_correct g v w z).mp yes)⟩
  · intro w
    have first : Safe (prepare a) (w ::: empty)
        (fun t => t = ((word w).bits ::: (g.eval (word w)).bits ::: empty))
        (prepTime.val w.length) := .det (prepare_det adet) (start w) rfl
    have read := (filterCmd_safe (g.eval (word w)).items).shift (word w).bits
    simp only [D.list_items] at read
    have readBound := read.weaken (scan w) (fun _ h => h)
    rw [Poly.val_add,Poly.val_add]
    refine .seq first ?_
    rintro _ rfl
    refine .seq readBound ?_
    rintro _ ⟨_,rfl,z,rfl⟩
    exact .det (report_det bdet) (result w z) trivial

theorem selection_code (h : ∀ p : Prog, Built p) : SelectionCode := by
  intro g v
  obtain ⟨c,b,sound,realize,_⟩ := selection_total h g v
  exact ⟨c,b,sound,realize⟩

#print axioms Exec.unshift
#print axioms word_code
#print axioms selection_total
#print axioms selection_code
end TreeTime.Stack
