import ProfileDense

/-! Exact arithmetic on actual physical targets. A network is supplied
before its number of assignments is known. Existence of a bounded table
is separate from a polynomial-time machine producing its encoding. -/
namespace Count.Profile
open TreeTime Evaluation

private theorem score_zero (a : Net) :
    ∀ j, counts a [] j = ([card (Labellings a),0][j]?).getD 0 := by
  intro j
  unfold counts
  cases j with
  | zero =>
    exact ((size_net a).congr (B := {y : Labellings a // ones a [] y.val = 0})
      ⟨fun y => ⟨y,rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩).eq
  | succ j =>
    have h : Size {y : Labellings a // ones a [] y.val = j + 1} 0 :=
      ⟨⟨[],by simp,fun x => (Nat.succ_ne_zero j x.property.symm).elim⟩,rfl⟩
    rw [h.eq]
    cases j <;> simp

theorem two_scores (a : Net) (L : List a.V) (u v : Nat)
    (pair : ∀ j, counts a L j = ([u,v][j]?).getD 0) :
    ∃ (t : Reduction.Target) (B : Nat),
      t.degree ≤ degreeCap (markCount a L) ∧ 0 < B ∧ B % 2 = 0 ∧
      Two (coeff t) t.degree B (multiplier a L) u v := by
  obtain ⟨t,B,lim,pos,par,_,ok⟩ := prescribed_parity a L 0
  exact ⟨t,B,lim,pos,par,Two.of_shift (coeff_cap t) ok.1
    (fun j => by rw [ok.2,pair j])⟩

theorem monomial (a : Net) :
    ∃ (t : Reduction.Target) (B : Nat),
      t.degree ≤ degreeCap (markCount a []) ∧ 0 < B ∧
      Two (coeff t) t.degree B (multiplier a []) (card (Labellings a)) 0 ∧
      coeff t B / multiplier a [] = card (Labellings a) ∧
      ∀ (d : Int) (b : Nat), d ≠ 0 → 0 < b →
        weighted (coeff t) t.degree d b / factor t.degree B (multiplier a []) d b =
          (card (Labellings a) : Int) := by
  obtain ⟨t,B,lim,pos,_,h⟩ := two_scores a [] _ _ (score_zero a)
  have p := multiplier_pos a []
  exact ⟨t,B,lim,pos,h,(h.coefficient_recover p).1,fun _ _ hd hb => h.recover hd hb p⟩

/-- The uniformity conclusion here is about the input networks. The
subsequent existence and arithmetic conclusions are pointwise. -/
theorem sharp_values {f : FunctionOnWords} (hf : SharpP f) :
    ∃ a : List Bool → Net, P word (fun w => (a w).code) ∧ ∀ w,
      ∃ (t : Reduction.Target) (B : Nat),
        t.degree ≤ degreeCap (markCount (a w) []) ∧ 0 < B ∧
        Two (coeff t) t.degree B (multiplier (a w) []) (f w) 0 ∧
        coeff t B / multiplier (a w) [] = f w ∧
        ∀ (d : Int) (b : Nat), d ≠ 0 → 0 < b →
          weighted (coeff t) t.degree d b / factor t.degree B (multiplier (a w) []) d b =
            (f w : Int) := by
  obtain ⟨a,time,cnt⟩ := hf.network
  refine ⟨a,time,fun w => ?_⟩
  have h := monomial (a w)
  rw [(cnt w).eq] at h
  exact h

theorem signed_values (f g d b : Nat) (hd : 0 < d) (hb : 0 < b) :
    ∃ (t : Reduction.Target) (A B : Nat), 0 < A ∧ 0 < B ∧ B % 2 = 0 ∧
      Two (coeff t) t.degree B A (d*(f+1)) (b*(g+1)) ∧
      0 < coeff t B ∧ 0 < coeff t (B+1) ∧
      weighted (coeff t) t.degree (-(d : Int)) b /
        (factor t.degree B A (-(d : Int)) b * d) = (f : Int) - g ∧
      (weighted (coeff t) t.degree (-(d : Int)) b = 0 ↔ f = g) ∧
      (0 < weighted (coeff t) t.degree (-(d : Int)) b ↔ g < f) := by
  obtain ⟨t,B,_,pos,par,_,ok⟩ := dense [d*(f+1),b*(g+1)] 0
  have h := Two.of_shift (u := d*(f+1)) (v := b*(g+1)) (coeff_cap t) ok.1 ok.2
  have p := multiplier_pos (binaryNet [d*(f+1),b*(g+1)]) (binaryMarks _)
  exact ⟨t,_,B,p,pos,par,h,h.nonempty_negative hd hb p par⟩

#print axioms two_scores
#print axioms monomial
#print axioms sharp_values
#print axioms signed_values
end Count.Profile
