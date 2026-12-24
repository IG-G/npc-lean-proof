import Deviation
import Reduction

/-!
The rescaling of Section 8 of the decision paper.

`encode` takes the bound `m` on the part numbers as a parameter, asking
only `0 < m` and `part i < m`, and sets the white length to `100 m`. The
rescaling therefore needs no new chart: raising that parameter from the
number of labels `m` to `(3 m) ^ e` replaces the white length `100 m` by
`100 (3 m) ^ e`, which is the substitution the section makes, and every
downstream theorem applies unchanged because the spacing facts it uses
are those of `Bounds`.

Two consequences are recorded here. The partition equivalence holds for
the rescaled chart, because `Lift.forward` and `Lift.reverse` are already
general in that parameter; and the deviation of the rescaled table, which
is three times the number of labels whatever the white length, satisfies
`deviation ^ e <= degree`. That inequality is the integer form of the
bound `deviation <= degree ^ (1 / e)` of the section, with no rational
exponent. The polynomial time bound for printing the rescaled table is
not proved here.
-/
namespace Reduction

open Lift Lift.Chart Boundary Boundary.Colour Point

variable {I : Type}

/-- The rescaled chart: the construction of Section 178 with the bound on
the part numbers raised to `(3 m) ^ e`. -/
def scaled (H J : Perm I) (parts : I → Nat) (l : Cover I) (e : Nat)
    (pos : 0 < l.xs.length) : Chart I :=
  encode H J parts ((3 * l.xs.length) ^ e) (Nat.pow_pos (by omega))

theorem scaled_L (H J : Perm I) (parts : I → Nat) (l : Cover I) (e : Nat)
    (pos : 0 < l.xs.length) :
    (scaled H J parts l e pos).L = 100 * (3 * l.xs.length) ^ e := rfl

/-- The raised bound is still a bound: `m <= 3 m <= (3 m) ^ e`. -/
theorem scaled_bound (parts : I → Nat) (l : Cover I) (e : Nat) (he : 0 < e)
    (bound : ∀ i, parts i < l.xs.length) (i : I) :
    parts i < (3 * l.xs.length) ^ e := by
  have h1 : parts i < 3 * l.xs.length := by have := bound i; omega
  have h2 : 3 * l.xs.length ≤ (3 * l.xs.length) ^ e :=
    Nat.le_self_pow (by omega) _
  omega

/-- The partition equivalence survives the rescaling. -/
theorem scaled_correct [DecidableEq I] (H J : Perm I) (parts : I → Nat)
    (l : Cover I) (anchor : I) (e : Nat) (he : 0 < e)
    (pos : 0 < l.xs.length) (bound : ∀ i, parts i < l.xs.length)
    (h : Full H.f) (hj : Full (fun i => H.f (J.f i))) :
    let s := scaled H J parts l e pos
    (∃ x : Perm I, (∀ i, parts (x.f i) = parts i) ∧
      ∀ i, J.f i = x.f (x.f (H.f (x.f i)))) ↔ Reached (s.output l anchor hj) := by
  let m := (3 * l.xs.length) ^ e
  have hm : 0 < m := Nat.pow_pos (by omega)
  refine Iff.trans ?_ ((scaled H J parts l e pos).relabel l anchor hj)
  constructor
  · rintro ⟨x, same, prod⟩
    exact (Lift.forward H J parts m hm hj x same prod).2
  · rintro ⟨R, eq⟩
    exact Lift.reverse H J parts m hm (scaled_bound parts l e he bound) l h R eq

/-- The deviation of the rescaled table is three times the number of
labels, exactly as before: the white length does not enter the count. -/
theorem scaled_deviation (H J : Perm I) (parts : I → Nat) (l : Cover I)
    (e : Nat) (pos : 0 < l.xs.length) :
    let s := scaled H J parts l e pos
    ((s.cover l).xs.filter s.isBlack).length = 3 * l.xs.length :=
  (scaled H J parts l e pos).black_count l

/-- The integer form of the sublinear bound: the deviation raised to the
power `e` is at most the degree. For `e = 1` this is the trivial bound;
each further power is bought with a longer white path. -/
theorem scaled_small (H J : Perm I) (parts : I → Nat) (l : Cover I)
    (e : Nat) (pos : 0 < l.xs.length) :
    let s := scaled H J parts l e pos
    ((s.cover l).xs.filter s.isBlack).length ^ e ≤ (s.cover l).xs.length := by
  intro s
  rw [scaled_deviation H J parts l e pos]
  have hL : s.L = 100 * (3 * l.xs.length) ^ e := rfl
  have step : (3 * l.xs.length) ^ e ≤ 3 * s.L * l.xs.length := by
    rw [hL]
    calc (3 * l.xs.length) ^ e
        ≤ 300 * (3 * l.xs.length) ^ e :=
          Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 300 * (3 * l.xs.length) ^ e * l.xs.length :=
          Nat.le_mul_of_pos_right _ pos
      _ = 3 * (100 * (3 * l.xs.length) ^ e) * l.xs.length := by
          rw [show 3 * (100 * (3 * l.xs.length) ^ e)
                = 300 * (3 * l.xs.length) ^ e from by omega]
  exact Nat.le_trans step (s.degree_ge l)

#print axioms scaled_L
#print axioms scaled_bound
#print axioms scaled_correct
#print axioms scaled_deviation
#print axioms scaled_small

end Reduction
