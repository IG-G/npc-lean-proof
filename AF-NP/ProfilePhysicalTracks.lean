import ProfileCycles

/-! Section 192. Propagate a value along R, applying an order-three map
at each step. The two independent readings are on D i and A (x i).
The proof uses the local equations R (T a) = C a. -/
namespace Count.Profile
open Lift Lift.Point
namespace Physical

variable {I B : Type} {s : Chart I} (w : Weave s) (r : B → B)

/-- A signal changes by r at each step. -/
abbrev Signal {A : Type} (f : A → A) :=
  {u : A → B // ∀ i, u (f i) = r (u i)}

def Along (f : Point s → B) : Prop :=
  ∀ a, f (s.C a) = r (f (w.T a))

/-- Each row of three green positions reverses the parity of the
positions in the interleaving. The three white positions repeat. -/
def paint (d a : I → B) : Point s → B
  | A i => a (w.x.g i)
  | Point.D i => d i
  | Z i => r (a i)
  | GA i k _ => if k % 2 = 0 then r (r (d (w.x.g i))) else a (w.x.g i)
  | GD i k _ => if k % 2 = 0 then r (a i) else d i
  | GZ i k _ => if k % 2 = 0 then r (d (w.x.f i)) else r (r (a (w.x.f i)))
  | FA i _ _ => a (w.x.g i)
  | FD i _ _ => r (a i)
  | FZ i _ _ => r (r (a (w.x.f i)))

variable (order : ∀ b, r (r (r b)) = b)
  (even : ∀ i, s.h i % 2 = 0)
  (eq : ∀ i, s.J.f i = w.x.f (w.x.f (s.H.f (w.x.f i))))

include order even eq in
private theorem paint_along (d a : I → B)
    (hd : ∀ i, d (w.x.f i) = r (r (d i)))
    (ha : ∀ i, a (w.x.f (s.H.f i)) = r (r (a i))) :
    Along w r (paint w r d a) := by
  intro t
  cases t with
  | GA i k h =>
    by_cases next : k+1 < s.h i
    · by_cases e : (k+1)%2 = 0 <;> simp [Chart.C, Weave.T, paint, next, e, order]
    · have hlast : (k+1)%2 = 0 := by have := even i; omega
      simp only [Chart.C, Weave.T, dite_eq_right next, paint, hlast, ↓reduceIte,
        Perm.right]
      simpa only [Perm.right] using hd (w.x.g i)
  | GD i k h =>
    by_cases next : k+1 < s.h i
    · by_cases e : k%2 = 0
      · have ho : (k+1)%2 ≠ 0 := by omega
        simp [Chart.C, Weave.T, paint, next, e, ho, order]
      · have ho : (k+1)%2 = 0 := by omega
        simp [Chart.C, Weave.T, paint, next, e, ho]
    · have ho : k%2 ≠ 0 := by have := even i; omega
      simp [Chart.C, Weave.T, paint, next, ho]
  | GZ i k h =>
    by_cases next : k < s.h i
    · by_cases e : k%2 = 0
      · have ho : (k+1)%2 ≠ 0 := by omega
        simp [Chart.C, Weave.T, paint, next, e, ho]
      · have ho : (k+1)%2 = 0 := by omega
        simp [Chart.C, Weave.T, paint, next, e, ho]
    · simp [Chart.C, Weave.T, paint, next, eq, ha]
  | FD i k h =>
    by_cases next : k+1 < s.L <;> simp [Chart.C, Weave.T, paint, next]
  | _ => simp [Chart.C, Weave.T, paint, order]

variable {f : Point s → B} (hf : Along w r f)

include order hf in
private theorem white (i : I) (k : Nat) (t : k < s.L) :
    f (FD i k t) = r (f (A (w.x.f i))) := by
  have move := hf (FD i k t)
  by_cases next : k+1 < s.L
  · have fa := hf (FA (w.x.f i) (k+1) next)
    have fz := hf (FZ (w.x.g i) (k+1) next)
    simp only [Chart.C, Weave.T, dite_eq_left next] at move
    simp only [Chart.C, Weave.T, Perm.left, Perm.right] at fa fz
    rw [move, fa, fz, order]
    exact white i (k+1) next
  · simpa only [Chart.C, Weave.T, dite_eq_right next] using move
termination_by s.L - k

include order hf in
private theorem whiteA (i : I) (k : Nat) (t : k < s.L) :
    f (FA i k t) = f (A i) := by
  have fa := hf (FA i k t)
  have fz := hf (FZ (w.x.g (w.x.g i)) k t)
  simp only [Chart.C, Weave.T, Perm.right] at fa fz
  rw [fa,fz,white w r order hf,Perm.right,order]

include order hf in
private theorem green (k : Nat) :
    (∀ i t, f (GZ i k t) = if k % 2 = 0 then r (f (Point.D (w.x.f i)))
      else r (r (f (A (w.x.f (w.x.f i)))))) ∧
    (∀ i t, f (GD i k t) = if k % 2 = 0 then r (f (A (w.x.f i))) else f (Point.D i)) ∧
    (∀ i t, f (GA i k t) = if k % 2 = 0 then r (r (f (Point.D (w.x.g i)))) else f (A i)) := by
  induction k with
  | zero =>
    have gz (i : I) : f (GZ i 0 (Nat.zero_le _)) = r (f (Point.D (w.x.f i))) :=
      hf (Z i)
    refine ⟨fun i _ => gz i, ?_, ?_⟩
    · intro i t
      simpa only [Chart.C, Weave.T, whiteA w r order hf, Nat.zero_mod, ↓reduceIte]
        using hf (Point.D i)
    · intro i t
      simpa only [Chart.C, Weave.T, gz, Perm.right, Nat.zero_mod, ↓reduceIte] using hf (A i)
  | succ k ih =>
    obtain ⟨_,gd,ga⟩ := ih
    have gz (i : I) (t : k+1 ≤ s.h i) :
        f (GZ i (k+1) t) = if (k+1)%2 = 0 then r (f (Point.D (w.x.f i)))
          else r (r (f (A (w.x.f (w.x.f i))))) := by
      have move := hf (GZ i k (by omega))
      simp only [Chart.C,Weave.T,dite_eq_left (show k < s.h i by omega),gd] at move
      rw [move]
      split <;> split <;> first | rfl | omega
    refine ⟨gz,?_,?_⟩
    · intro i t
      have move := hf (GD i k (by omega))
      simp only [Chart.C,Weave.T,dite_eq_left t,ga,Perm.left] at move
      rw [move]
      split <;> split <;> first | rfl | apply order | omega
    · intro i t
      have move := hf (GA i k (by omega))
      simp only [Chart.C,Weave.T,dite_eq_left t,gz,Perm.right] at move
      rw [move]
      split <;> first | rfl | apply order

include order even hf in
private theorem reconstruct : paint w r (fun i => f (Point.D i))
    (fun i => f (A (w.x.f i))) = f := by
  funext t
  cases t with
  | A i => simp [paint]
  | D i => rfl
  | Z i =>
    have := s.greenPos i
    have move := hf (GD i (s.h i - 1) (by omega))
    have endp : ¬ s.h i - 1 + 1 < s.h i := by omega
    have odd : (s.h i - 1)%2 ≠ 0 := by have := even i; omega
    simpa only [Chart.C, Weave.T, dite_eq_right endp,
      (green w r order hf _).2.2, ite_eq_right odd, paint]
      using move.symm
  | GZ i k t => exact ((green w r order hf k).1 i t).symm
  | GD i k t => exact ((green w r order hf k).2.1 i t).symm
  | GA i k t => simp only [paint,Perm.right,(green w r order hf k).2.2]
  | FD i k t => exact (white w r order hf i k t).symm
  | FA i k t => simp only [paint,Perm.right,whiteA w r order hf]
  | FZ i k t =>
    simpa only [Chart.C,Weave.T,white w r order hf,paint] using (hf (FZ i k t)).symm

include order even eq hf in
private theorem ends :
    (∀ i, f (Point.D (w.x.f i)) = r (r (f (Point.D i)))) ∧
    (∀ i, f (A (w.x.f (w.x.f (s.H.f i)))) = r (r (f (A (w.x.f i))))) := by
  constructor
  · intro i
    have := s.greenPos (w.x.f i)
    have move := hf (GA (w.x.f i) (s.h (w.x.f i) - 1) (by omega))
    have last : s.h (w.x.f i) - 1 + 1 = s.h (w.x.f i) := by omega
    simpa [Chart.C,Weave.T,last,(green w r order hf _).1,even] using move
  · intro i
    have move := hf (GZ (w.x.g i) (s.h (w.x.g i)) (Nat.le_refl _))
    have z : f (Z i) = r (f (A (w.x.f i))) :=
      congrFun (reconstruct w r order even hf).symm (Z i)
    simpa [Chart.C,Weave.T,eq,z] using move

private theorem along_iff : Along w r f ↔ ∀ i, f (w.R.f i) = r (f i) := by
  constructor
  · intro h i
    have e := h (w.backT i)
    rwa [w.factor,w.T_backT] at e
  · intro h i
    rw [w.factor,h]

/-- Each return rotates the signal twice. Reading at A (x i) absorbs
the conjugation between the first return on the A points and xH. -/
def trackIso (ord : ∀ b, r (r (r b)) = b)
    (ev : ∀ i, s.h i % 2 = 0)
    (rel : ∀ i, s.J.f i = w.x.f (w.x.f (s.H.f (w.x.f i)))) :
    Iso (Signal r w.R.f)
      (Signal (r ∘ r) w.x.f × Signal (r ∘ r) (w.x.f ∘ s.H.f)) where
  toFun p :=
    let hf := (along_iff w r).mpr p.property
    let h := ends w r ord ev rel hf
    (⟨fun i => p.val (Point.D i),h.1⟩,⟨fun i => p.val (A (w.x.f i)),h.2⟩)
  invFun v := ⟨paint w r v.1.val v.2.val, (along_iff w r).mp
    (paint_along w r ord ev rel _ _ v.1.property v.2.property)⟩
  left p := Subtype.ext (reconstruct w r ord ev ((along_iff w r).mpr p.property))
  right v := Prod.ext (Subtype.ext rfl) (Subtype.ext (funext fun i => by
    change paint w r v.1.val v.2.val (A (w.x.f i)) = v.2.val i
    rw [paint,w.x.left]))

#print axioms trackIso

private def rot (u : Fin 3 → Bool) (j : Fin 3) := u (j+1)

private theorem rot_order (u : Fin 3 → Bool) : rot (rot (rot u)) = u := by
  funext j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with e | e | e <;> subst j <;> rfl

private def signals {A : Type} (f : A → A) : Iso (Phase f) (Signal rot f) where
  toFun p := ⟨p.val, fun i => funext (p.property i)⟩
  invFun p := ⟨p.val, fun i => congrFun (p.property i)⟩
  left _ := rfl
  right _ := rfl

private def twice (f : I → I) : Iso (Signal (rot ∘ rot) f) (Inv (cube f)) where
  toFun p := ⟨fun i => p.val i 0, fun i => by
    change p.val (f (f (f i))) 0 = p.val i 0
    rw [p.property,p.property,p.property]
    rfl⟩
  invFun p := ⟨fun i j => if j = 0 then p.val i else
        if j = 1 then p.val (f (f i)) else p.val (f i), by
    intro i
    funext j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with e | e | e <;> subst j
    · rfl
    · exact p.property i
    · rfl⟩
  left p := by
    apply Subtype.ext
    funext i j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with e | e | e <;> subst j
    · rfl
    · exact (congrFun (p.property (f i)) 0).trans (congrFun (p.property i) 2)
    · exact congrFun (p.property i) 0
  right _ := rfl

end Physical

open Physical
variable {I : Type} (H J : Perm I) (part : I → Nat) (m : Nat) (hm : 0 < m)
  (x : Partitions H J part)

/-- Independent Boolean choices on R-cycles and on the two small permutations. -/
def liftIso : Iso (Inv (liftSolution H J part m hm x).val.f)
    (Inv x.val.f × Inv (x.val.f ∘ H.f)) :=
  trackIso (interleave H J part m hm x) (id : Bool → Bool) (fun _ => rfl)
    (by intro i; simp only [encode]; omega) x.property.2

/-- Independent Boolean choices on R³-cycles, with both small cubes. -/
def liftCubeIso : Iso (Inv (cube (liftSolution H J part m hm x).val.f))
    (Inv (cube x.val.f) × Inv (cube (x.val.f ∘ H.f))) :=
  ((phaseIso _).trans (signals _)).trans
    ((trackIso (interleave H J part m hm x) rot rot_order
      (by intro i; simp only [encode]; omega) x.property.2).trans
      ((twice _).prod (twice _)))

#print axioms liftIso
#print axioms liftCubeIso
end Count.Profile
