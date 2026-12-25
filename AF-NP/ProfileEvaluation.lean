import ProfilePartition

/-! Exact finite sums on two consecutive genera. These are arithmetic
identities about a coefficient function. They assert no complexity bound
for its construction, evaluation or representation. -/
namespace Count.Profile.Evaluation

def weighted (coeff : Nat → Nat) (n : Nat) (a : Int) (b : Nat) : Int :=
  ((List.range (n+1)).map fun j => (coeff j : Int) * a^j * (b : Int)^(n-j)).sum

def mass (coeff : Nat → Nat) (n : Nat) : Nat :=
  ((List.range (n+1)).map coeff).sum

def moment (coeff : Nat → Nat) (n : Nat) : Nat :=
  ((List.range (n+1)).map fun j => j * coeff j).sum

def factor (n B A : Nat) (a : Int) (b : Nat) : Int :=
  (A : Int) * a^B * (b : Int)^(n-B)

/-- Either specified coefficient may vanish. In particular no restriction
on B is needed when both are zero. -/
structure Two (coeff : Nat → Nat) (n B A u v : Nat) : Prop where
  cap : ∀ j, n < j → coeff j = 0
  first : coeff B = A * u
  second : coeff (B+1) = A * v
  outside : ∀ j, j ≠ B → j ≠ B+1 → coeff j = 0

section FiniteSum
variable {α : Type} [Add α] [Zero α]
  [Std.LawfulLeftIdentity (fun a b : α => a+b) (0 : α)]
  [Std.LawfulRightIdentity (fun a b : α => a+b) (0 : α)]
  [Std.Associative (fun a b : α => a+b)]

private theorem sum_step (f : Nat → α) (m : Nat) :
    ((List.range (m+1)).map f).sum = ((List.range m).map f).sum + f m := by
  rw [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Std.LawfulRightIdentity.right_id (op := fun a b : α => a+b)]

private theorem sum_stable (f : Nat → α) {m n : Nat} (le : m ≤ n)
    (out : ∀ j, m ≤ j → j < n → f j = 0) :
    ((List.range n).map f).sum = ((List.range m).map f).sum := by
  induction le with
  | refl => rfl
  | @step i hi ih =>
    rw [sum_step,out i hi (by omega),Std.LawfulRightIdentity.right_id (op := fun a b : α => a+b)]
    exact ih (fun j hj lt => out j hj (by omega))

private theorem sum_two (f : Nat → α) {n B : Nat}
    (cap : ∀ j, n < j → f j = 0)
    (out : ∀ j, j ≠ B → j ≠ B+1 → f j = 0) :
    ((List.range (n+1)).map f).sum = f B + f (B+1) := by
  have e : ((List.range (n+1)).map f).sum = ((List.range (B+2)).map f).sum := by
    rcases Nat.le_total (n+1) (B+2) with le | le
    · exact (sum_stable f le (fun j h _ => cap j h)).symm
    · exact sum_stable f le (fun j h _ => out j (by omega) (by omega))
  have before := sum_stable f (Nat.zero_le B) (fun j _ h => out j (by omega) (by omega))
  rw [e,sum_step,sum_step,before,List.range_zero,List.map_nil,List.sum_nil,
    Std.LawfulLeftIdentity.left_id (op := fun a b : α => a+b)]

end FiniteSum

variable {coeff : Nat → Nat} {n B A u v d b f g : Nat}

/-- Read off the two coefficients from a shifted list, including
the empty-fibre case. -/
theorem Two.of_shift (cap : ∀ j, n < j → coeff j = 0)
    (below : ∀ j, j < B → coeff j = 0)
    (shift : ∀ j, coeff (B+j) = A * ([u,v][j]?).getD 0) : Two coeff n B A u v := by
  refine ⟨cap,shift 0,shift 1,?_⟩
  intro j hj hk
  by_cases lt : j < B
  · exact below j lt
  have e : j = B + ((j - (B+2))+2) := by omega
  rw [e,shift]
  simp

theorem Two.weighted_eq (h : Two coeff n B A u v) (a : Int) (b : Nat) :
    weighted coeff n a b =
      (A : Int) * u * a^B * (b : Int)^(n-B) +
      (A : Int) * v * a^(B+1) * (b : Int)^(n-(B+1)) := by
  unfold weighted
  rw [sum_two _ (n := n) (B := B) (fun j lt => by simp [h.cap j lt])
    (fun j h₁ h₂ => by simp [h.outside j h₁ h₂])]
  simp only [h.first,h.second,Int.natCast_mul]

theorem Two.mass_eq (h : Two coeff n B A u v) : mass coeff n = A * u + A * v := by
  rw [mass,sum_two coeff h.cap h.outside,h.first,h.second]

theorem Two.moment_eq (h : Two coeff n B A u v) :
    moment coeff n = B * (A * u) + (B+1) * (A * v) := by
  unfold moment
  rw [sum_two _ (n := n) (B := B) (fun j lt => by simp [h.cap j lt])
    (fun j h₁ h₂ => by simp [h.outside j h₁ h₂])]
  rw [h.first,h.second]

/-- At a/b the weight of the second coefficient cancels one factor
of b. Even if B+1 exceeds n, the identity holds as the second coefficient
must then vanish. -/
theorem Two.rational (h : Two coeff n B A u (b*v)) (a : Int) (hb : 0 < b) :
    weighted coeff n a b = factor n B A a b * ((u : Int) + a * v) := by
  rw [h.weighted_eq,factor,Int.mul_add,Int.natCast_mul,Int.pow_succ]
  congr 1
  · ac_rfl
  · by_cases hi : B < n
    · have eq : n-B = (n-(B+1))+1 := by omega
      rw [eq,Int.pow_succ]
      ac_rfl
    · have e := h.second.symm.trans (h.cap (B+1) (by omega))
      simp only [Nat.mul_eq_zero,Nat.ne_of_gt hb,false_or] at e
      rcases e with rfl | rfl <;> simp

theorem Two.monomial (h : Two coeff n B A f 0) (a : Int) (b : Nat) :
    weighted coeff n a b = factor n B A a b * f := by
  rw [h.weighted_eq,factor]
  simp
  ac_rfl

theorem factor_ne_zero {a : Int} (ha : a ≠ 0) (hb : 0 < b) (hA : 0 < A) :
    factor n B A a b ≠ 0 :=
  Int.mul_ne_zero (Int.mul_ne_zero (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hA))
    (Int.pow_ne_zero ha)) (Int.pow_ne_zero (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hb)))

theorem Two.recover (h : Two coeff n B A f 0) {a : Int} (ha : a ≠ 0)
    (hb : 0 < b) (hA : 0 < A) :
    weighted coeff n a b / factor n B A a b = (f : Int) :=
  Int.ediv_eq_of_eq_mul_right (factor_ne_zero ha hb hA) (h.monomial a b)

theorem Two.negative (h : Two coeff n B A (d*f) (b*g)) (hb : 0 < b) :
    weighted coeff n (-(d : Int)) b =
      factor n B A (-(d : Int)) b * d * ((f : Int) - g) := by
  rw [h.rational _ hb,Int.natCast_mul,Int.neg_mul,← Int.sub_eq_add_neg,← Int.mul_sub,
    ← Int.mul_assoc]

theorem Two.negative_recover (h : Two coeff n B A (d*f) (b*g))
    (hd : 0 < d) (hb : 0 < b) (hA : 0 < A) :
    weighted coeff n (-(d : Int)) b / (factor n B A (-(d : Int)) b * d) = (f : Int) - g :=
  Int.ediv_eq_of_eq_mul_right
    (Int.mul_ne_zero (factor_ne_zero (by omega) hb hA) (by omega))
    (h.negative hb)

theorem Two.negative_zero (h : Two coeff n B A (d*f) (b*g))
    (hd : 0 < d) (hb : 0 < b) (hA : 0 < A) :
    weighted coeff n (-(d : Int)) b = 0 ↔ f = g := by
  have ne : factor n B A (-(d : Int)) b * d ≠ 0 :=
    Int.mul_ne_zero (factor_ne_zero (by omega) hb hA) (by omega)
  rw [h.negative hb,Int.mul_eq_zero,Int.sub_eq_zero,Int.ofNat_inj]
  exact ⟨fun t => t.resolve_left ne, Or.inr⟩

private theorem factor_pos (hd : 0 < d) (hb : 0 < b) (hA : 0 < A) :
    0 < factor n B A d b * d :=
  Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (Int.pow_pos (by omega)))
    (Int.pow_pos (by omega))) (by omega)

theorem Two.negative_pos (h : Two coeff n B A (d*f) (b*g))
    (hd : 0 < d) (hb : 0 < b) (hA : 0 < A) (even : B % 2 = 0) :
    0 < weighted coeff n (-(d : Int)) b ↔ g < f := by
  have e : factor n B A (-(d : Int)) b = factor n B A d b := by
    unfold factor
    rw [Int.neg_pow,even]
    simp
  rw [h.negative hb,e]
  have p := Int.mul_lt_mul_left (a := factor n B A d b * d) (b := 0)
    (c := (f : Int) - g) (factor_pos hd hb hA)
  rw [Int.mul_zero] at p
  rw [p]
  omega

theorem Two.negative_pos_odd (h : Two coeff n B A (d*f) (b*g))
    (hd : 0 < d) (hb : 0 < b) (hA : 0 < A) (odd : B % 2 = 1) :
    0 < weighted coeff n (-(d : Int)) b ↔ f < g := by
  have e : factor n B A (-(d : Int)) b = -factor n B A d b := by
    unfold factor
    rw [Int.neg_pow,odd]
    simp [Int.mul_neg,Int.neg_mul]
  rw [h.negative hb,e,Int.neg_mul,Int.neg_mul,Int.neg_pos]
  have p := Int.mul_lt_mul_left (a := factor n B A d b * d) (b := (f : Int) - g)
    (c := 0) (factor_pos hd hb hA)
  rw [Int.mul_zero] at p
  rw [p]
  omega

/-- Cross multiplication also has a value on an empty fibre. No
division by the total mass occurs. -/
theorem Two.mean (h : Two coeff n B A u v) (hA : 0 < A) :
    (2 * moment coeff n = (2*B+1) * mass coeff n ↔ v = u) ∧
    ((2*B+1) * mass coeff n < 2 * moment coeff n ↔ u < v) := by
  rw [h.mass_eq,h.moment_eq]
  have e : A*v = A*u ↔ v = u := ⟨Nat.mul_left_cancel hA,congrArg (A * ·)⟩
  have t := Nat.mul_lt_mul_left (b := u) (c := v) hA
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc]
  omega

theorem Two.nonempty_mean (h : Two coeff n B A (g+1) (f+1)) (hA : 0 < A) :
    0 < mass coeff n ∧
    (2 * moment coeff n = (2*B+1) * mass coeff n ↔ f = g) ∧
    ((2*B+1) * mass coeff n < 2 * moment coeff n ↔ g < f) := by
  have e := h.mean hA
  have p : 0 < A * (g+1) := Nat.mul_pos hA (Nat.succ_pos g)
  refine ⟨?_,?_,?_⟩
  · rw [h.mass_eq]
    omega
  · rw [e.1]
    omega
  · rw [e.2]
    omega

theorem Two.empty (h : Two coeff n B A 0 0) :
    mass coeff n = 0 ∧ moment coeff n = 0 ∧ ∀ a b, weighted coeff n a b = 0 := by
  simp [h.mass_eq,h.moment_eq,h.monomial]

theorem Two.extrema (h : Two coeff n B A u v) (hA : 0 < A) :
    (0 < coeff (B+1) ↔ 0 < v) ∧
    ((∃ j, B+1 ≤ j ∧ 0 < coeff j) ↔ 0 < v) ∧
    ((∃ j, j ≤ B ∧ 0 < coeff j) ↔ 0 < u) := by
  have hi : 0 < coeff (B+1) ↔ 0 < v := by
    rw [h.second,← Nat.mul_lt_mul_left (b := 0) (c := v) hA,Nat.mul_zero]
  have lo : 0 < coeff B ↔ 0 < u := by
    rw [h.first,← Nat.mul_lt_mul_left (b := 0) (c := u) hA,Nat.mul_zero]
  refine ⟨hi,⟨?_,fun p => ⟨B+1,Nat.le_refl _,hi.mpr p⟩⟩,
    ⟨?_,fun p => ⟨B,Nat.le_refl _,lo.mpr p⟩⟩⟩
  · rintro ⟨j,le,pos⟩
    have e : j = B+1 := by
      apply Classical.byContradiction
      intro ne
      have := h.outside j (by omega) ne
      omega
    exact hi.mp (e ▸ pos)
  · rintro ⟨j,le,pos⟩
    have e : j = B := by
      apply Classical.byContradiction
      intro ne
      have := h.outside j ne (by omega)
      omega
    exact lo.mp (e ▸ pos)

/-- Specialization to the signed integer polynomial uses b = 1. -/
theorem Two.integer (h : Two coeff n B A u v) (a : Int) :
    weighted coeff n a 1 = (A : Int) * a^B * ((u : Int) + a*v) := by
  have e : Two coeff n B A u (1*v) := by simpa using h
  simpa [factor,Int.one_pow] using e.rational a (by decide)

/-- Positive shift kills the constant term, even when both coefficients
are nonzero. -/
theorem Two.at_zero (h : Two coeff n B A u v) (p : 0 < B) :
    weighted coeff n 0 1 = 0 := by
  rw [h.integer]
  cases B with
  | zero => contradiction
  | succ k => simp [Int.pow_succ]

/-- Numbering the site labels affects the degree through a multiple
of twelve. No bound on their individual values is needed here. -/
theorem degree_formula {I : Type} (z : Partition I) :
    z.n = 600*z.l.xs.length*z.l.xs.length + 4*z.l.xs.length +
      12*(z.l.xs.map z.part).sum := by
  rw [Partition.n,z.chart.degree]
  have add (l : List I) :
      (l.map (fun i => 4 + 3*z.chart.h i + 3*z.chart.L)).sum =
        600*z.l.xs.length*l.length + 4*l.length + 12*(l.map z.part).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.length_cons,
        Nat.mul_succ,Nat.mul_succ]
      simp only [Partition.chart,Lift.encode]
      omega
  exact add z.l.xs

theorem degree_mod_four {I : Type} (z : Partition I) : z.n % 4 = 0 := by
  rw [degree_formula]
  simp [Nat.add_mod,Nat.mul_mod]

private theorem cycles_le {I : Type} (f : I → I) (xs : List I) :
    Completion.cycles f xs ≤ xs.length := by
  classical
  induction xs with
  | nil => simp [Completion.cycles]
  | cons i xs ih =>
    rw [Completion.cycles,List.length_cons]
    split <;> omega

/-- Sufficient room for the shift, including when there are no
solutions. In the graph construction the site count is at least 504T. -/
theorem shift_pos {I : Type} (z : Partition I) (K T k : Nat)
    (hK : K ≤ z.l.xs.length) (hT : 2*T ≤ z.l.xs.length) : 0 < z.B K T k := by
  have hp := z.positive
  have room := Nat.le_mul_of_pos_right z.l.xs.length hp
  have cj := cycles_le z.J.f z.l.xs
  unfold Partition.B offset
  rw [degree_formula]
  change 0 < (_ + 1 + 12*k - (3*z.l.xs.length*(100*z.l.xs.length) + _ + K + 468*T))/2
  have eq (m : Nat) : 3*m*(100*m) = 300*(m*m) := by
    rw [show 300 = 3*100 from rfl]
    ac_rfl
  rw [eq,Nat.mul_assoc]
  omega

/-- The arithmetic effect of a subdivision. The hypotheses isolate
the combinatorial facts that J retains its cycle count and the overhead
increases by six. Positivity avoids clipping at zero. -/
theorem shift_flip {I I' : Type} (z : Partition I) (w : Partition I') (K T k : Nat)
    (same : Completion.cycles w.J.f w.l.xs = Completion.cycles z.J.f z.l.xs)
    (hz : 0 < z.B K T k) (hw : 0 < w.B (K+6) T k) :
    z.B K T k % 2 + w.B (K+6) T k % 2 = 1 := by
  have z4 := degree_mod_four z
  have w4 := degree_mod_four w
  have lm {A : Type} (p : Partition A) : (3*p.l.xs.length*p.chart.L) % 4 = 0 := by
    simp [Partition.chart,Lift.encode,Nat.mul_mod]
  have lz := lm z
  have lw := lm w
  unfold Partition.B offset at hz hw ⊢
  rw [same] at hw ⊢
  omega

/-- Both coefficients can be made positive without changing the
decoded gap. The parity condition fixes its sign. -/
theorem Two.nonempty_negative (h : Two coeff n B A (d*(f+1)) (b*(g+1)))
    (hd : 0 < d) (hb : 0 < b) (hA : 0 < A) (even : B % 2 = 0) :
    0 < coeff B ∧ 0 < coeff (B+1) ∧
    weighted coeff n (-(d : Int)) b / (factor n B A (-(d : Int)) b * d) = (f : Int) - g ∧
    (weighted coeff n (-(d : Int)) b = 0 ↔ f = g) ∧
    (0 < weighted coeff n (-(d : Int)) b ↔ g < f) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h.first]
    exact Nat.mul_pos hA (Nat.mul_pos hd (Nat.succ_pos f))
  · rw [h.second]
    exact Nat.mul_pos hA (Nat.mul_pos hb (Nat.succ_pos g))
  · rw [h.negative_recover hd hb hA]
    omega
  · rw [h.negative_zero hd hb hA]
    omega
  · rw [h.negative_pos hd hb hA even]
    omega

/-- At fixed negative integers no extra denominator copies are needed. -/
theorem Two.negative_integer (h : Two coeff n B A (d*f) g)
    (hd : 0 < d) (hA : 0 < A) :
    weighted coeff n (-(d : Int)) 1 = (A : Int) * (-(d : Int))^B * d * ((f : Int) - g) ∧
    (weighted coeff n (-(d : Int)) 1 = 0 ↔ f = g) ∧
    (B % 2 = 0 → (0 < weighted coeff n (-(d : Int)) 1 ↔ g < f)) := by
  have e : Two coeff n B A (d*f) (1*g) := by simpa using h
  refine ⟨?_,e.negative_zero hd (by decide) hA,e.negative_pos hd (by decide) hA⟩
  simpa [factor,Int.one_pow] using e.negative (by decide)

theorem Two.shift_bound (h : Two coeff n B A u v) (hA : 0 < A) (hv : 0 < v) :
    B < n := by
  have p := Nat.mul_pos hA hv
  by_cases le : B < n
  · exact le
  · have := h.second.symm.trans (h.cap (B+1) (by omega))
    omega

theorem Two.coefficient_recover (h : Two coeff n B A f g) (hA : 0 < A) :
    coeff B / A = f ∧ coeff (B+1) / A = g := by
  rw [h.first,h.second,Nat.mul_div_cancel_left _ hA,Nat.mul_div_cancel_left _ hA]
  exact ⟨rfl,rfl⟩

#print axioms Two.of_shift
#print axioms Two.weighted_eq
#print axioms Two.rational
#print axioms Two.recover
#print axioms Two.negative_recover
#print axioms Two.negative_zero
#print axioms Two.negative_pos
#print axioms Two.negative_pos_odd
#print axioms Two.nonempty_negative
#print axioms Two.negative_integer
#print axioms Two.mean
#print axioms Two.nonempty_mean
#print axioms Two.empty
#print axioms Two.extrema
#print axioms Two.at_zero
#print axioms Two.coefficient_recover
#print axioms degree_formula
#print axioms shift_pos
#print axioms shift_flip

end Count.Profile.Evaluation
