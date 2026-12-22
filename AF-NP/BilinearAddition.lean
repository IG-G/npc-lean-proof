import BilinearProfiles

/-! Addition of two bilinear profiles by coordinatewise addition of gaps.
The statements include the separate padded representation of zero. -/
namespace Bilinear

def Placed {n : Nat} (C : Lift.Perm (Fin n)) (e : Vec) : Prop :=
  ∃ (X : Lift.Perm (Fin n)) (m : I → Fin n),
    Target C.f m ∧ X.f = Lift.physical ∧ Arcs X.f m nextM e ∧
    Covered X.f m ∧ (m 0).val = 0

def padding (a b c d : Nat) := if a+b+c+d = 0 then 1 else 0

def canonical (a b c d : Nat) := gaps a b c d (padding a b c d)

theorem canonical_pos (a b c d : Nat) : ∀ i, 0 < canonical a b c d i := by
  apply gaps_pos
  unfold padding
  split <;> omega

theorem placed_exists (e : Vec) (pos : ∀ i, 0 < e i) :
    ∃ C : Lift.Perm (Fin (List.ofFn e).sum), Placed C e := by
  obtain ⟨C,X,m,h⟩ := placement_zero e pos
  exact ⟨C,X,m,h⟩

theorem Placed.exact {n a b c d k : Nat} {C : Lift.Perm (Fin n)}
    (h : Placed C (gaps a b c d k)) : Exact C a b c d := by
  obtain ⟨X,m,tar,hx,ar,cov,_⟩ := h
  exact on_gaps tar hx ar cov

theorem gaps_add (a b c d k u v w y l : Nat) :
    (fun i => gaps a b c d k i + gaps u v w y l i) =
      gaps (a+u) (b+v) (c+w) (d+y) (k+l) := by
  funext i
  simp only [gaps,Nat.add_mul]
  omega

theorem values_add (a b c d u v w y i j : Nat) :
    value (a+u) (b+v) (c+w) (d+y) i j =
      value a b c d i j + value u v w y i j := by
  unfold value
  have plus (p : Prop) [Decidable p] (r s : Nat) :
      (if p then r+s else 0) = (if p then r else 0) + (if p then s else 0) := by
    split <;> rfl
  rw [plus, plus, plus, plus]
  omega

/-- Each of the two targets and the target of the summed gaps is rooted
at zero and given the same pairing, in its own degree. -/
theorem addition (a b c d u v w y : Nat) :
    let e := canonical a b c d
    let f := canonical u v w y
    let g := fun i => e i + f i
    ∃ (C : Lift.Perm (Fin (List.ofFn e).sum))
      (D : Lift.Perm (Fin (List.ofFn f).sum))
      (E : Lift.Perm (Fin (List.ofFn g).sum)),
    Placed C e ∧ Placed D f ∧ Placed E g ∧ Exact C a b c d ∧ Exact D u v w y ∧
    (List.ofFn g).sum = (List.ofFn e).sum + (List.ofFn f).sum ∧
    ∀ i j, coefficient E i j = coefficient C i j + coefficient D i j := by
  intro e f g
  have eg : g = gaps (a+u) (b+v) (c+w) (d+y)
      (padding a b c d+padding u v w y) := gaps_add _ _ _ _ _ _ _ _ _ _
  obtain ⟨C,hC⟩ := placed_exists e (canonical_pos a b c d)
  obtain ⟨D,hD⟩ := placed_exists f (canonical_pos u v w y)
  obtain ⟨E,hE⟩ := placed_exists g (fun i => Nat.add_pos_left (canonical_pos a b c d i) _)
  have hc : Exact C a b c d := hC.exact
  have hd : Exact D u v w y := hD.exact
  refine ⟨C,D,E,hC,hD,hE,hc,hd,?_,?_⟩
  · rw [eg]
    dsimp only [e,f,canonical]
    rw [gaps_sum,gaps_sum,gaps_sum]
    omega
  · have he : Exact E (a+u) (b+v) (c+w) (d+y) :=
      Placed.exact (C := E) (k := padding a b c d+padding u v w y) (eg ▸ hE)
    intro i j
    rw [hc,hd,he,values_add]

#print axioms addition
end Bilinear
