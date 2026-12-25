import ProfileNetwork
import DegreeAudit

/-! Local statements for the fibre polynomial construction. The global
composition is in ProfileConstruction, with the coefficientwise theorem
and its dense binary size bound in ProfileRealization and ProfileDense. -/
namespace Count.Profile
open TreeTime GraphSAT FourPositions GraphLabels

/-- A gap in a vertex list has two copies u,v. The previous and
following roles are f and g. Both connections touching u carry D. -/
theorem forced (f u v g : Action) (hu : ∀ i, u (u i) = i) (hv : ∀ i, v (v i) = i)
    (a : ∀ i, u (f i) = D i) (b : ∀ i, v (u i) = D i) (c : ∀ i, g (v i) = i) :
    f = v ∧ g = v ∧ u = D ∘ v ∧ v ∘ D = D ∘ v := by
  have du (i) : D (u i) = v i := by rw [← b (u i),hu]
  have uc (i) : u i = D (v i) := by
    rw [← du]
    cases u i <;> rfl
  have ud (i) : u (D i) = v i := by
    rw [uc (D i),← b i,hv,du]
  refine ⟨funext (fun i => ?_), funext (fun i => ?_), funext uc, funext (fun i => ?_)⟩
  · rw [← ud,← a,hu]
  · exact (congrArg g (hv i)).symm.trans (c (v i))
  · change v (D i) = D (v i)
    rw [← uc,← b i,hv]

def copySum (a : Six) := cycles (p a) + cycles (D ∘ p a)

theorem triangle_totals (a b c : Six) (ab : a.1 ≠ b.1) (bc : b.1 ≠ c.1) (ca : c.1 ≠ a.1) :
    edge a b + edge b c + edge c a + 16 * (copySum a + copySum b + copySum c) = 284 ∧
    4 * (6 + 24 + 12) + sources a b + sources b c + sources c a = 184 := by
  rw [(edge_cycles a b ab).1,(edge_cycles b c bc).1,(edge_cycles c a ca).1,
    (edge_cycles a b ab).2,(edge_cycles b c bc).2,(edge_cycles c a ca).2]
  simp only [copySum,copy_cycles]
  revert ab bc ca
  generalize a.1 = x
  generalize b.1 = y
  generalize c.1 = z
  cases x <;> cases y <;> cases z <;> decide

/-- The two pairs of copies and the two roles traversed between
successive first roles act trivially on an incoming position. -/
theorem through (a : Six) (i : Point) :
    let pair := p a ∘ (D ∘ p a)
    (pair ∘ p a ∘ pair ∘ p a) i = i := by
  obtain ⟨x,j⟩ := a
  cases x <;> cases j <;> cases i <;> decide

private def label (l : Label) : Six := (colour l,extra l)

section
variable {T : Nat} (a : Net) (r : Fin T → Edge (formula a).V (formula a).Q)
  (onto : Function.Surjective r)

def block (x : Decorated a r) (v : a.V) :=
  U (label (x.val (.inl (lit (.inl v) false)))) (label (x.val (.inl (palette .mid))))

theorem block_sum (x : Decorated a r) (L : List a.V) :
    (L.map (fun v => cycles (block a r x v))).sum + 2 * ones a L (wire a r x) =
      4 * L.length := by
  unfold ones
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,block,score_cycles]
    unfold wire at *
    simp only [label,decide_eq_true_eq]
    split <;> simp_all <;> omega

include onto in
/-- Count the decorated graph labellings by the number of cycles
of the comparison words. Repeated wire positions are allowed. -/
theorem word_histogram (L : List a.V) (j : Nat) :
    card {x : Decorated a r //
      (L.map (fun v => cycles (block a r x v))).sum + 2 * j = 4 * L.length} =
    card {y : Labellings a // ones a L y.val = j} * (6 * 2^(exponent a + T)) := by
  have eq : (fun x : Decorated a r =>
      (L.map (fun v => cycles (block a r x v))).sum + 2 * j = 4 * L.length) =
      (fun x => ones a L (wire a r x) = j) := by
    funext x
    apply propext
    have := block_sum a r x L
    omega
  rw [eq]
  exact histogram a r onto L j

end
#print axioms through
#print axioms block_sum
#print axioms word_histogram
#print axioms forced
#print axioms triangle_totals
end Count.Profile
