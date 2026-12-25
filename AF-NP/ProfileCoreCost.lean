import ProfileCoreLabels
import ProfileCost

/-! The x³ contribution of the graph before adding relays. A product
contributes the cycles of qp. A copy contributes the same invariant on
each of three independent rows and one further choice at its source. -/
namespace Count.Profile.Core
open FourPositions
open GraphSlots (Motion Directed Copy Occ vertex)
open GraphLabels (Labelling)
open GraphSAT (Pos)
variable {V E : Type} {g : E → Bool → V}

namespace Cube

variable (m : Motion E)

private def step (d : Directed E) : Action := m.role (d,true) ∘ m.role (d,false)

private abbrev CopyRows (k : Copy E) :=
  Inv (m.copy k) × Inv (m.copy k) × Inv (m.copy k) × Inv (cube (m.copySource k))

private abbrev Rows (d : Directed E) :=
  Inv (step m d) × Inv (cube (m.edgeSource d)) ×
    ((j t : Bool) → CopyRows m ((d,j),t))

private def assemble (r : (d : Directed E) → Rows m d) : Site E → Bool
  | .prod d .B i => (r d).1.val (m.role (d,true) i)
  | .prod d _ i => (r d).1.val i
  | .es d i => (r d).2.1.val i
  | .dup ((d,j),t) .a i => ((r d).2.2 j t).1.val i
  | .dup ((d,j),t) .b i => ((r d).2.2 j t).2.1.val i
  | .dup ((d,j),t) .c i => ((r d).2.2 j t).2.2.1.val i
  | .cs ((d,j),t) i => ((r d).2.2 j t).2.2.2.val i

private theorem assemble_inv (r : (d : Directed E) → Rows m d) (i : Site E) :
    assemble m r (cube (act m) i) = assemble m r i := by
  cases i with
  | prod d t i =>
    cases t
    · exact (r d).1.property i
    · rfl
    · exact (r d).1.property i
    · exact (r d).1.property i
  | dup k z i =>
    obtain ⟨⟨d,j⟩,t⟩ := k
    cases z
    · exact ((r d).2.2 j t).1.property i
    · exact ((r d).2.2 j t).2.1.property i
    · exact ((r d).2.2 j t).2.2.1.property i
  | es d i => exact (r d).2.1.property i
  | cs k i =>
    obtain ⟨⟨d,j⟩,t⟩ := k
    exact ((r d).2.2 j t).2.2.2.property i

variable (order : ∀ d i, step m d (step m d (step m d (step m d i))) = i)
  (u : Inv (cube (act m)))

private theorem atB (d : Directed E) (i : Point) :
    u.val (.prod d .A (m.role (d,true) i)) = u.val (.prod d .B i) :=
  u.property (.prod d .B i)

private theorem atC (d : Directed E) (i : Point) :
    u.val (.prod d .A (step m d i)) = u.val (.prod d .C i) :=
  (atB m u d _).trans (u.property (.prod d .C i))

private theorem atD (d : Directed E) (i : Point) :
    u.val (.prod d .A (step m d (step m d i))) = u.val (.prod d .D i) :=
  (atC m u d _).trans (u.property (.prod d .D i))

include order in
private theorem atA (d : Directed E) (i : Point) :
    u.val (.prod d .A (step m d i)) = u.val (.prod d .A i) := by
  have move : u.val (.prod d .A (step m d (step m d (step m d (step m d i))))) =
      u.val (.prod d .A (step m d i)) :=
    (atD m u d _).trans (u.property (.prod d .A (step m d i)))
  rw [order] at move
  exact move.symm

private def rowsIso (ord : ∀ d i, step m d (step m d (step m d (step m d i))) = i) :
    Iso ((d : Directed E) → Rows m d) (Inv (cube (act m))) where
  toFun r := ⟨assemble m r,assemble_inv m r⟩
  invFun v d :=
    (⟨fun i => v.val (.prod d .A i),atA m ord v d⟩,
     ⟨fun i => v.val (.es d i),fun i => v.property (.es d i)⟩,
     fun j t =>
       (⟨fun i => v.val (.dup ((d,j),t) .a i),fun i => v.property (.dup ((d,j),t) .a i)⟩,
        ⟨fun i => v.val (.dup ((d,j),t) .b i),fun i => v.property (.dup ((d,j),t) .b i)⟩,
        ⟨fun i => v.val (.dup ((d,j),t) .c i),fun i => v.property (.dup ((d,j),t) .c i)⟩,
        ⟨fun i => v.val (.cs ((d,j),t) i),fun i => v.property (.cs ((d,j),t) i)⟩))
  left _ := rfl
  right v := by
    apply Subtype.ext
    funext a
    cases a with
    | prod d t i =>
      cases t
      · rfl
      · exact atB m v d i
      · exact (atA m ord v d i).symm.trans (atC m v d i)
      · exact (atA m ord v d i).symm.trans
          ((atA m ord v d (step m d i)).symm.trans (atD m v d i))
    | dup k z i => cases z <;> rfl
    | _ => rfl

theorem both {C : Bool → Type} {n m : Nat}
    (a : Cost (C false) n) (b : Cost (C true) m) : Cost ((i : Bool) → C i) (n+m) :=
  (a.prod b).congr
    ⟨fun x => Bool.rec x.1 x.2,fun f => (f false,f true),fun _ => rfl,
     fun _ => funext (by intro i; cases i <;> rfl)⟩

theorem triple {C : Pos → Type} {n m k : Nat}
    (a : Cost (C .left) n) (b : Cost (C .mid) m) (c : Cost (C .right) k) :
    Cost ((i : Pos) → C i) (n+m+k) :=
  ((a.prod b).prod c).congr
    ⟨fun x => Pos.rec x.1.1 x.1.2 x.2,fun f => ((f .left,f .mid),f .right),
     fun _ => rfl,fun _ => funext (by intro i; cases i <;> rfl)⟩

private def uncurry {A B : Type} (C : A × B → Type) :
    Iso ((i : A) → (j : B) → C (i,j)) ((k : A × B) → C k) :=
  ⟨fun u k => u k.1 k.2,fun v i j => v (i,j),fun _ => rfl,fun _ => rfl⟩

private theorem involution {f : Action} (sq : ∀ i, f (f i) = i) : cube f = f := by
  funext i
  exact sq (f i)

private theorem four_rows (f : Action) (sq : ∀ i, f (f i) = i) (h : Cost (Inv f) (cycles f)) :
    Cost (Inv f × Inv f × Inv f × Inv (cube f)) (4*cycles f) := by
  rw [involution sq,show 4*cycles f = cycles f+(cycles f+(cycles f+cycles f)) by omega]
  exact h.prod (h.prod (h.prod h))

variable (zero : AllSix g) (x : Labelling g)

private def label (o : Occ E) : Six := lab (x.val (vertex g o))

include zero in
private theorem copies (o : Occ E) :
    Cost ((t : Bool) → CopyRows (motion g x.val) (o,t)) (4 * copySum (label x o)) := by
  let a := label x o
  have sum : 4 * copySum a = 4*cycles (D ∘ p a) + 4*cycles (p a) := by
    unfold copySum
    omega
  rw [sum]
  apply both
  · simp only [CopyRows,motion,copy,Bool.false_eq_true,↓reduceIte,role_lab zero]
    exact four_rows _ (fun i => (copy_involution a i).2) (cost_Dp a)
  · simp only [CopyRows,motion,copy,↓reduceIte,role_lab zero]
    exact four_rows _ (fun i => (involutions a i).1) (cost_p a)

private def amount (a b : Six) :=
  cycles (F b a) + (cycles (edgeSource a b) + (4*copySum a + 4*copySum b))

include zero in
private theorem direction (d : Directed E) :
    Cost (Rows (motion g x.val) d) (amount (label x (d,false)) (label x (d,true))) := by
  let a := label x (d,false)
  let b := label x (d,true)
  have diff : a.1 ≠ b.1 := by
    obtain ⟨e,j⟩ := d
    cases j
    · exact (x.property e).2
    · exact Ne.symm (x.property e).2
  apply Cost.prod
  · simp only [step,motion,role_lab zero]
    exact cost_F b a
  apply Cost.prod
  · simp only [motion,role_lab zero]
    change Cost (Inv (cube (edgeSource a b))) (cycles (edgeSource a b))
    rw [involution (fun i => (edge_orders a b i).2 diff)]
    exact cost_edgeSource a b
  · exact both (copies zero x (d,false)) (copies zero x (d,true))

private def total (a b : Six) := edge a b + 8*(copySum a + copySum b)

private abbrev BothRows (e : E) := (j : Bool) → Rows (motion g x.val) (e,j)

include zero in
private theorem undirected (e : E) :
    Cost (BothRows x e) (total (lab (x.val (g e false))) (lab (x.val (g e true)))) := by
  let a := lab (x.val (g e false))
  let b := lab (x.val (g e true))
  have sum : total a b = amount a b + amount b a := by
    unfold total amount edge sources
    omega
  rw [sum]
  apply both
  · exact direction zero x (e,false)
  · exact direction zero x (e,true)

private def extension (z : AllSix g) :
    Iso ((k : Directed E) → Rows (motion g x.val) k) (Inv (cube (act (motion g x.val)))) := by
  apply rowsIso
  intro d i
  simp only [step,motion,role_lab z]
  exact (edge_orders (label x (d,true)) (label x (d,false)) i).1

private theorem sum_total (a b c : Six) (ab : a.1 ≠ b.1) (bc : b.1 ≠ c.1)
    (ca : c.1 ≠ a.1) : total a b + total b c + total c a = 284 := by
  have h := (triangle_totals a b c ab bc ca).1
  unfold total
  omega

variable {T : Nat} {r : Fin T → E}

private theorem triangle (z : AllSix (triangles g r)) (y : Labelling (triangles g r))
    (i : Fin T) : Cost ((j : Pos) → BothRows y (i,j)) 284 := by
  let a := lab (y.val (.inl (g (r i) false)))
  let b := lab (y.val (.inl (g (r i) true)))
  let c := lab (y.val (.inr i))
  have sum := sum_total a b c (y.property (i,.left)).2
    (y.property (i,.mid)).2 (y.property (i,.right)).2
  rw [← sum]
  apply triple
  · exact undirected z y (i,.left)
  · exact undirected z y (i,.mid)
  · exact undirected z y (i,.right)

theorem triangles_cost (z : AllSix (triangles g r)) (y : Labelling (triangles g r)) :
    Cost (Inv (cube (act (motion (triangles g r) y.val)))) (284*T) := by
  have all := cost_all (C := fun i => (j : Pos) → BothRows y (i,j)) (triangle z y)
  have both := all.congr (uncurry (BothRows y))
  have rows := both.congr (uncurry (Rows (motion (triangles g r) y.val)))
  exact rows.congr (extension y z)

end Cube

/-- Each triangle contributes 284 cycles to the cube, including its
product and copy sources. This value is independent of every label bit. -/
theorem core_cost {T : Nat} {r : Fin T → E} (z : AllSix (triangles g r))
    (y : Labelling (triangles g r)) :
    Cost (Inv (cube (act (motion (triangles g r) y.val)))) (284*T) :=
  Cube.triangles_cost z y

theorem solution_cost {T : Nat} {r : Fin T → E} (ρ : GraphSlots.Rotation (triangles g r))
    (z : AllSix (triangles g r)) (y : Labelling (triangles g r)) :
    Cost (Inv (cube (solution ρ z y).val.f)) (284*T) :=
  core_cost z y

#print axioms core_cost
#print axioms solution_cost
end Count.Profile.Core
