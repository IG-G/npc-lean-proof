import SixAssembly
import SixCycles
import BilinearProfiles

/-! Exact bivariate coefficients on the entire labelled physical fibre.
The six independent parameters can vanish in any combination. -/
namespace Six
open Bilinear (coefficient Level weight thirds_eq)
open Count Count.Profile

variable {a b c d e f p₀ p₁ p₂ p₃ p₄ n : Nat}

def grade : Ticket a b c d e f → Nat × Nat
  | .inl _ => (0,0)
  | .inr (.inl _) => (1,0)
  | .inr (.inr (.inl _)) => (0,1)
  | .inr (.inr (.inr (.inl _))) => (1,1)
  | .inr (.inr (.inr (.inr (.inl _)))) => (2,0)
  | .inr (.inr (.inr (.inr (.inr _)))) => (2,1)

def value (a b c d e f i j : Nat) : Nat :=
  (if (0,0) = (i,j) then a else 0) +
  ((if (1,0) = (i,j) then b else 0) +
  ((if (0,1) = (i,j) then c else 0) +
  ((if (1,1) = (i,j) then d else 0) +
  ((if (2,0) = (i,j) then e else 0) +
   (if (2,1) = (i,j) then f else 0)))))

def Exact (C : Lift.Perm (Fin n)) (a b c d e f : Nat) : Prop :=
  ∀ i j, coefficient C i j = value a b c d e f i j

private theorem score {C R : Lift.Perm (Fin n)} {m : I → Fin n}
    (tar : Target C.f m) (x : Ticket a b c d e f) (q : Vec)
    (ar : Arcs (R.inv.comp C).f m (pat x).ret ((pat x).seg q))
    (cov : Covered (R.inv.comp C).f m) : weight C R = grade x := by
  let l := Lift.Cover.fin n
  have len : l.xs.length = n := List.length_ofFn
  unfold weight genus
  rw [thirds_eq]
  rcases x with x | x | x | x | x | x
  · have s := scoreA l C R (R.inv.comp C) m q tar rfl ar cov
    rw [len] at s
    simp only [grade, Prod.mk.injEq]
    dsimp only [l] at s
    omega
  · have s := scoreB l C R (R.inv.comp C) m q tar rfl ar cov
    rw [len] at s
    simp only [grade, Prod.mk.injEq]
    dsimp only [l] at s
    omega
  · have s := scoreC l C R (R.inv.comp C) m q tar rfl ar cov
    rw [len] at s
    simp only [grade, Prod.mk.injEq]
    dsimp only [l] at s
    omega
  · have s := scoreD l C R (R.inv.comp C) m q tar rfl ar cov
    rw [len] at s
    simp only [grade, Prod.mk.injEq]
    dsimp only [l] at s
    omega
  · have s := scoreE l C R (R.inv.comp C) m q tar rfl ar cov
    rw [len] at s
    simp only [grade, Prod.mk.injEq]
    dsimp only [l] at s
    omega
  · have s := scoreF l C R (R.inv.comp C) m q tar rfl ar cov
    rw [len] at s
    simp only [grade, Prod.mk.injEq]
    dsimp only [l] at s
    omega

/-- The bijection has the indicated weights for any placement with
these positive gaps. The physical cycle is the predecessor. -/
theorem labelled (ex : ExhaustiveFits) {C X : Lift.Perm (Fin n)} {m : I → Fin n}
    (tar : Target C.f m) (hx : X.f = Lift.physical)
    (ar : Arcs X.f m nextM (gaps a b c d e f p₀ p₁ p₂ p₃ p₄)) (cov : Covered X.f m) :
    ∃ w : Iso (Ticket a b c d e f) (Lift.Solutions C.f Lift.physical),
      ∀ x, weight C (w.toFun x).val = grade x := by
  rw [← hx]
  obtain ⟨w,hw⟩ := assembly ex tar ar cov
  exact ⟨w, fun x => score tar x (coord p₀ p₁ p₂ p₃ p₄ x) (hw x).1 (hw x).2⟩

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

private theorem ticket_size (a b c d e f i j : Nat) :
    Size {x : Ticket a b c d e f // grade x = (i,j)} (value a b c d e f i j) := by
  exact sum_size (constant_size a ((0,0) = (i,j))) (sum_size
    (constant_size b ((1,0) = (i,j))) (sum_size
      (constant_size c ((0,1) = (i,j))) (sum_size
        (constant_size d ((1,1) = (i,j))) (sum_size
          (constant_size e ((2,0) = (i,j))) (constant_size f ((2,1) = (i,j)))))))

theorem level_size {C : Lift.Perm (Fin n)}
    (w : Iso (Ticket a b c d e f) (Lift.Solutions C.f Lift.physical))
    (hw : ∀ x, weight C (w.toFun x).val = grade x) (i j : Nat) :
    Size (Level C i j) (value a b c d e f i j) := by
  apply Size.congr _ (restrictIso w (fun x => grade x = (i,j))
    (fun R => weight C R.val = (i,j)) (fun x => by rw [hw]))
  exact ticket_size _ _ _ _ _ _ _ _

private theorem bound {C X : Lift.Perm (Fin n)} {m : I → Fin n}
    (pos : 0 < n) (tar : Target C.f m) (hx : X.f = Lift.physical)
    (ar : Arcs X.f m nextM (gaps a b c d e f p₀ p₁ p₂ p₃ p₄)) (cov : Covered X.f m) :
    ∀ i j, value a b c d e f i j ≤ coefficient C i j := by
  have inj : ∃ w : Ticket a b c d e f → Lift.Solutions C.f Lift.physical,
      Function.Injective w ∧ ∀ x, weight C (w x).val = grade x := by
    rw [← hx]
    obtain ⟨w,hi,hw⟩ := tickets_inject tar ar cov
    exact ⟨w,hi,fun x => score tar x (coord p₀ p₁ p₂ p₃ p₄ x) (hw x).1 (hw x).2⟩
  obtain ⟨w,hi,hw⟩ := inj
  intro i j
  let emb (x : {x : Ticket a b c d e f // grade x = (i,j)}) : Level C i j :=
    ⟨w x.val,(hw x.val).trans x.property⟩
  have ei : Function.Injective emb := fun _ _ he =>
    Subtype.ext (hi (congrArg Subtype.val he))
  have fin : Size (Level C i j) (coefficient C i j) :=
    ((rows_size _).congr (printedIso ⟨n,pos,C⟩)).part _
  obtain ⟨ys,sy⟩ := fin
  obtain ⟨xs,sx⟩ := ticket_size a b c d e f i j
  have nd : (xs.xs.map emb).Nodup :=
    List.Pairwise.map emb (fun _ _ ne eq => ne (ei eq)) xs.nodup
  have le := List.Nodup.length_le_of_subset nd (show xs.xs.map emb ⊆ ys.xs from
    fun {_} _ => ys.all _)
  rwa [List.length_map,sx,sy] at le

/-- Without exhaustive coverage or elimination, all six intervals still
give distinct solutions with the specified scores simultaneously. -/
theorem lower (a b c d e f p₀ p₁ p₂ p₃ p₄ : Nat)
    (h : 0 < a+b+c+d+e+f+p₀+p₁+p₂+p₃+p₄) :
    ∃ (n : Nat) (C : Lift.Perm (Fin n)) (m : I → Fin n),
      n = 207*a+216*b+186*c+168*d+156*e+138*f+204*p₀+231*p₁+444*p₂+360*p₃+495*p₄ ∧
      0 < n ∧ n % 3 = 0 ∧ Completion.cycles C.f (List.ofFn id) + 6 = n ∧
      (m 0).val = 0 ∧ Target C.f m ∧
      Arcs Lift.physical m nextM (gaps a b c d e f p₀ p₁ p₂ p₃ p₄) ∧
      ∀ i j, value a b c d e f i j ≤ coefficient C i j := by
  obtain ⟨n,C,X,m,size,tar,hx,ar,cov,first⟩ :
      ∃ (n : Nat) (C X : Lift.Perm (Fin n)) (m : I → Fin n),
        n = 207*a+216*b+186*c+168*d+156*e+138*f+204*p₀+231*p₁+444*p₂+360*p₃+495*p₄ ∧
        Target C.f m ∧ X.f = Lift.physical ∧
        Arcs X.f m nextM (gaps a b c d e f p₀ p₁ p₂ p₃ p₄) ∧ Covered X.f m ∧ (m 0).val = 0 := by
    obtain ⟨C,X,m,rest⟩ :=
      placement_zero (gaps a b c d e f p₀ p₁ p₂ p₃ p₄) (gaps_pos h)
    exact ⟨_,C,X,m,gaps_sum a b c d e f p₀ p₁ p₂ p₃ p₄,rest⟩
  have pos : 0 < n := by omega
  have defect := (target_cycles (Lift.Cover.fin n) tar).trans List.length_ofFn
  exact ⟨n,C,m,size,pos,by omega,defect,first,tar,hx ▸ ar,bound pos tar hx ar cov⟩

/-- A placed target has exactly the required coefficients, including all
zero entries outside the three by two array. -/
theorem on_gaps (ex : ExhaustiveFits) {C X : Lift.Perm (Fin n)} {m : I → Fin n}
    (tar : Target C.f m) (hx : X.f = Lift.physical)
    (ar : Arcs X.f m nextM (gaps a b c d e f p₀ p₁ p₂ p₃ p₄)) (cov : Covered X.f m) :
    Exact C a b c d e f := by
  obtain ⟨w,hw⟩ := labelled ex tar hx ar cov
  exact fun i j => (level_size w hw i j).eq

/-- Realization using all eleven rows of the integral construction. -/
theorem construction (ex : ExhaustiveFits) (a b c d e f p₀ p₁ p₂ p₃ p₄ : Nat)
    (h : 0 < a+b+c+d+e+f+p₀+p₁+p₂+p₃+p₄) :
    ∃ (n : Nat) (C : Lift.Perm (Fin n)) (m : I → Fin n),
      n = 207*a+216*b+186*c+168*d+156*e+138*f+204*p₀+231*p₁+444*p₂+360*p₃+495*p₄ ∧
      0 < n ∧ (m 0).val = 0 ∧ Target C.f m ∧
      Arcs Lift.physical m nextM (gaps a b c d e f p₀ p₁ p₂ p₃ p₄) ∧ Exact C a b c d e f := by
  obtain ⟨C,X,m,tar,hx,ar,cov,first⟩ :=
    placement_zero (gaps a b c d e f p₀ p₁ p₂ p₃ p₄) (gaps_pos h)
  have size := gaps_sum a b c d e f p₀ p₁ p₂ p₃ p₄
  exact ⟨_,C,m,size,by omega,first,tar,hx ▸ ar,on_gaps ex tar hx ar cov⟩

/-- The full fibre polynomial has the six prescribed coefficients.
For the zero request use the first neutral direction once. -/
theorem universal (ex : ExhaustiveFits) (a b c d e f : Nat) :
    ∃ (n : Nat) (C : Lift.Perm (Fin n)),
      0 < n ∧ n = 207*a+216*b+186*c+168*d+156*e+138*f+
        (if a+b+c+d+e+f = 0 then 204 else 0) ∧
      Completion.cycles C.f (List.ofFn id) + 6 = n ∧
      ∀ i j, coefficient C i j = value a b c d e f i j := by
  let k := if a+b+c+d+e+f = 0 then 1 else 0
  have pos : 0 < a+b+c+d+e+f+k+0+0+0+0 := by unfold k; split <;> omega
  obtain ⟨n,C,_,size,hn,_,tar,_,exactC⟩ := construction ex a b c d e f k 0 0 0 0 pos
  have defect := target_cycles (Lift.Cover.fin n) tar
  have len : (Lift.Cover.fin n).xs.length = n := List.length_ofFn
  rw [len] at defect
  exact ⟨n,C,hn,by unfold k at size; split at size <;> split <;> omega,defect,exactC⟩

#print axioms lower
#print axioms on_gaps
#print axioms construction
#print axioms universal
#print axioms labelled
#print axioms level_size
end Six
