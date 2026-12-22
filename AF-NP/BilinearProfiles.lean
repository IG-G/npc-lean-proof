import BilinearExhaustive
import BilinearCycles
import BilinearStatistic

/-! Exact bivariate coefficients on the entire labelled physical fibre.
The four independent parameters can vanish in any combination. -/
namespace Bilinear
open Count Count.Profile

variable {a b c d k n : Nat}

def grade : Ticket a b c d → Nat × Nat
  | .inl _ => (0,0)
  | .inr (.inl _) => (1,0)
  | .inr (.inr (.inl _)) => (0,1)
  | .inr (.inr (.inr _)) => (1,1)

noncomputable def weight (C R : Lift.Perm (Fin n)) :=
  (genus C R, thirds (Lift.Cover.fin n) R)

abbrev Level (C : Lift.Perm (Fin n)) (i j : Nat) :=
  {R : Lift.Solutions C.f Lift.physical // weight C R.val = (i,j)}

noncomputable def coefficient (C : Lift.Perm (Fin n)) (i j : Nat) :=
  card (Level C i j)

def value (a b c d i j : Nat) : Nat :=
  (if (0,0) = (i,j) then a else 0) +
  ((if (1,0) = (i,j) then b else 0) +
  ((if (0,1) = (i,j) then c else 0) +
   (if (1,1) = (i,j) then d else 0)))

def Exact (C : Lift.Perm (Fin n)) (a b c d : Nat) : Prop :=
  ∀ i j, coefficient C i j = value a b c d i j

private theorem score {C R : Lift.Perm (Fin n)} {m : I → Fin n}
    (tar : Target C.f m) (x : Ticket a b c d) (q : Vec)
    (ar : Arcs (R.inv.comp C).f m (pat x).ret ((pat x).seg q))
    (cov : Covered (R.inv.comp C).f m) : weight C R = grade x := by
  let l := Lift.Cover.fin n
  have len : l.xs.length = n := List.length_ofFn
  unfold weight genus
  rw [thirds_eq]
  rcases x with x | x | x | x
  · have e := scoreA l C R (R.inv.comp C) m q tar rfl ar cov
    rw [len] at e
    simp only [grade, Prod.mk.injEq]
    dsimp only [l] at e
    omega
  · have e := scoreB l C R (R.inv.comp C) m q tar rfl ar cov
    rw [len] at e
    simp only [grade, Prod.mk.injEq]
    dsimp only [l] at e
    omega
  · have e := scoreU l C R (R.inv.comp C) m q tar rfl ar cov
    rw [len] at e
    simp only [grade, Prod.mk.injEq]
    dsimp only [l] at e
    omega
  · have e := scoreD l C R (R.inv.comp C) m q tar rfl ar cov
    rw [len] at e
    simp only [grade, Prod.mk.injEq]
    dsimp only [l] at e
    omega

/-- The bijection has the indicated weights for any placement with
these positive gaps. The physical cycle is the predecessor. -/
theorem labelled {C X : Lift.Perm (Fin n)} {m : I → Fin n}
    (tar : Target C.f m) (hx : X.f = Lift.physical)
    (ar : Arcs X.f m nextM (gaps a b c d k)) (cov : Covered X.f m) :
    ∃ w : Iso (Ticket a b c d) (Lift.Solutions C.f Lift.physical),
      ∀ x, weight C (w.toFun x).val = grade x := by
  rw [← hx]
  obtain ⟨w,hw⟩ := assembly exhaustive tar ar cov
  exact ⟨w, fun x => score tar x (coord k x) (hw x).1 (hw x).2⟩

private def restrictIso {A B : Type} (e : Iso A B) (p : A → Prop) (q : B → Prop)
    (aligned : ∀ a, p a ↔ q (e.toFun a)) :
    Iso {x // p x} {x // q x} where
  toFun x := ⟨e.toFun x.val, (aligned x.val).mp x.property⟩
  invFun x := ⟨e.invFun x.val, (aligned _).mpr (by rw [e.right]; exact x.property)⟩
  left _ := Subtype.ext (e.left _)
  right _ := Subtype.ext (e.right _)

private def sumIso {A B : Type} (p : A ⊕ B → Prop) :
    Iso ({x : A // p (.inl x)} ⊕ {y : B // p (.inr y)}) {z // p z} where
  toFun
    | .inl x => ⟨.inl x.val,x.property⟩
    | .inr y => ⟨.inr y.val,y.property⟩
  invFun
    | ⟨.inl x,h⟩ => .inl ⟨x,h⟩
    | ⟨.inr y,h⟩ => .inr ⟨y,h⟩
  left x := by cases x <;> rfl
  right x := by rcases x with ⟨x | y,_⟩ <;> rfl

private theorem sum_size {A B : Type} {p : A ⊕ B → Prop} {r s : Nat}
    (h : Size {x : A // p (.inl x)} r) (k : Size {y : B // p (.inr y)} s) :
    Size {z // p z} (r+s) := by
  obtain ⟨l,rfl⟩ := h
  obtain ⟨t,rfl⟩ := k
  exact Size.congr ⟨_,GraphSAT.combine_length l t⟩ (sumIso p)

private theorem constant_size (n : Nat) (p : Prop) [Decidable p] :
    Size { _x : Fin n // p } (if p then n else 0) := by
  split
  · rename_i h
    exact (size_fin n).congr ⟨fun i => ⟨i,h⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  · rename_i h
    exact ⟨⟨[], by simp, fun x => (h x.property).elim⟩,rfl⟩

theorem level_size {C : Lift.Perm (Fin n)}
    (w : Iso (Ticket a b c d) (Lift.Solutions C.f Lift.physical))
    (hw : ∀ x, weight C (w.toFun x).val = grade x) (i j : Nat) :
    Size (Level C i j) (value a b c d i j) := by
  apply Size.congr _ (restrictIso w (fun x => grade x = (i,j))
    (fun R => weight C R.val = (i,j)) (fun x => by rw [hw]))
  exact sum_size (constant_size a ((0,0) = (i,j))) (sum_size
    (constant_size b ((1,0) = (i,j))) (sum_size
      (constant_size c ((0,1) = (i,j))) (constant_size d ((1,1) = (i,j)))))

/-- A placed target has exactly the required coefficients, including all
zero entries outside the two by two array. -/
theorem on_gaps {C X : Lift.Perm (Fin n)} {m : I → Fin n}
    (tar : Target C.f m) (hx : X.f = Lift.physical)
    (ar : Arcs X.f m nextM (gaps a b c d k)) (cov : Covered X.f m) :
    Exact C a b c d := by
  obtain ⟨w,hw⟩ := labelled tar hx ar cov
  exact fun i j => (level_size w hw i j).eq

/-- The gap formula, rooted at zero, with arbitrary nonnegative padding.
The hypothesis ensures that all eight gaps are positive. -/
theorem construction (a b c d k : Nat) (h : 0 < a+b+c+d+k) :
    ∃ (n : Nat) (C : Lift.Perm (Fin n)) (m : I → Fin n),
      n = 36*a+30*b+48*c+27*d+30*k ∧ 0 < n ∧ (m 0).val = 0 ∧
      Target C.f m ∧ Arcs Lift.physical m nextM (gaps a b c d k) ∧ Exact C a b c d := by
  obtain ⟨C,X,m,tar,hx,ar,cov,first⟩ := placement_zero (gaps a b c d k) (gaps_pos h)
  have size := gaps_sum a b c d k
  exact ⟨_,C,m,size,by omega,first,tar,hx ▸ ar,on_gaps tar hx ar cov⟩

/-- Every nonnegative bilinear polynomial is the full fibre histogram. -/
theorem universal (a b c d : Nat) :
    ∃ (n : Nat) (C : Lift.Perm (Fin n)),
      0 < n ∧ n = 36*a+30*b+48*c+27*d+(if a+b+c+d = 0 then 30 else 0) ∧
      ∀ i j, coefficient C i j = value a b c d i j := by
  let k := if a+b+c+d = 0 then 1 else 0
  have pos : 0 < a+b+c+d+k := by unfold k; split <;> omega
  obtain ⟨n,C,_,size,hn,_,_,_,exactC⟩ := construction a b c d k pos
  exact ⟨n,C,hn,by unfold k at size; split at size <;> split <;> omega,exactC⟩

#print axioms on_gaps
#print axioms construction
#print axioms universal
#print axioms labelled
#print axioms level_size
end Bilinear
