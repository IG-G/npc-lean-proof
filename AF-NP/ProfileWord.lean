import ProfileRoute

/-! The actual public two- and eight-group connections. A local
coordinate frame identifies the product after one traversal, including
the constants spanning the end of the word. -/
namespace Count.Profile.Route
open FourPositions Lift

private theorem collapse {I : Type} [DecidableEq I] (r : Route (I × Point))
    (f : I × Point → I × Point) (g : Action) (start last : I) (next : I → I)
    (walk : ∀ P : I → Prop, P start → (∀ i, i ≠ last → P i → P (next i)) → ∀ i, P i)
    (frame : I → Perm Point)
    (step : ∀ i x, r.link.f (f (i,(frame i).f x)) =
      if i = last then (start,(frame start).f (g x)) else (next i,(frame (next i)).f x))
    (res : ∀ i x, r.res (i,x) = if i = last then 1 else 0)
    (hg : ∀ i, g (g i) = i) {n : Nat} (h : Cost (Inv g) n) :
    Cost (r.States f) n := by
  have move (u : r.States f) (i : I) (x : Point) (j : Fin 3) :
      u.val (i,(frame i).f x) j = u.val (start,(frame start).f x) j := by
    refine walk (fun k => u.val (k,(frame k).f x) j = _) rfl ?_ i
    intro k hk ih
    have d := u.property (k,(frame k).f x) j
    rw [step,res,ite_eq_right hk,ite_eq_right hk,Fin.add_zero] at d
    exact d.trans ih
  refine (once g hg h).congr (Iso.symm ?_)
  refine ⟨fun u => ⟨fun x => u.val (start,(frame start).f x),?_⟩,
    fun v => ⟨fun i => v.val ((frame i.1).g i.2),?_⟩,?_,?_⟩
  · intro x j
    have d := u.property (last,(frame last).f x) j
    rw [step,res,ite_eq_left rfl,ite_eq_left rfl,move u last] at d
    exact d
  · rintro ⟨i,y⟩ j
    obtain ⟨x,rfl⟩ : ∃ x, (frame i).f x = y := ⟨_,(frame i).right y⟩
    rw [step,res]
    by_cases hi : i = last
    · simp only [ite_eq_left hi,Perm.left]
      exact v.property x j
    · simp only [ite_eq_right hi,Perm.left,Fin.add_zero]
  · intro u
    apply Subtype.ext
    funext ⟨i,y⟩ j
    have d := move u i ((frame i).g y) j
    rw [Perm.right] at d
    exact d.symm
  · intro v
    exact Subtype.ext (funext fun x => congrArg v.val ((frame start).left x))

def pair : Route (Bool × Point) where
  link := ⟨fun x => (!x.1,x.2),fun x => (!x.1,x.2),by simp,by simp⟩
  res x := if x.1 then 1 else 0

def twin (a : Six) := along (fun _ : Bool => p a)

private def permP (a : Six) : Perm Point :=
  ⟨p a,p a,fun i => (involutions a i).1,fun i => (involutions a i).1⟩

theorem identity_cost {A : Type} {n} (h : Size A n) : Cost (Inv (id : A → A)) n :=
  (Size.arr h (show Size Bool 2 from ⟨GraphSlots.bits,rfl⟩)).congr
    ⟨fun f => ⟨f,fun _ => rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩

theorem pair_cost (a : Six) : Cost (pair.States (twin a)) 4 := by
  refine collapse pair (twin a) id false true (!·) ?_
    (fun b => if b then permP a else ⟨id,id,fun _ => rfl,fun _ => rfl⟩)
    ?_ ?_ (fun _ => rfl) (identity_cost ⟨GraphSlots.points,rfl⟩)
  · intro P h d i
    cases i
    · exact h
    · exact d false (by decide) h
  · intro i x
    cases i
    · rfl
    · exact Prod.ext rfl (involutions a x).1
  · intro i x; cases i <;> rfl

inductive Eight where
  | A | B | C | D | E | F | G | H
  deriving DecidableEq

namespace Eight

def tag : Iso Eight (Bool × Bool × Bool) where
  toFun
    | .A => (false,false,false)
    | .B => (true,false,false)
    | .C => (true,false,true)
    | .D => (false,false,true)
    | .E => (false,true,false)
    | .F => (true,true,false)
    | .G => (true,true,true)
    | .H => (false,true,true)
  invFun
    | (false,false,false) => .A
    | (true,false,false) => .B
    | (true,false,true) => .C
    | (false,false,true) => .D
    | (false,true,false) => .E
    | (true,true,false) => .F
    | (true,true,true) => .G
    | (false,true,true) => .H
  left i := by cases i <;> rfl
  right := by rintro ⟨i,j,k⟩; cases i <;> cases j <;> cases k <;> rfl

def next : Eight → Eight
  | .A => .B
  | .B => .C
  | .C => .D
  | .D => .E
  | .E => .F
  | .F => .G
  | .G => .H
  | .H => .A

def advance : Eight × Point → Eight × Point
  | (.A,x) => (.B,x)
  | (.B,x) => (.C,s x)
  | (.C,x) => (.D,x)
  | (.D,x) => (.E,GraphSlots.back (κ x))
  | (.E,x) => (.F,x)
  | (.F,x) => (.G,z x)
  | (.G,x) => (.H,x)
  | (.H,x) => (.A,s (κ x))

def undo : Eight × Point → Eight × Point
  | (.B,x) => (.A,x)
  | (.C,x) => (.B,s x)
  | (.D,x) => (.C,x)
  | (.E,x) => (.D,κ (z x))
  | (.F,x) => (.E,x)
  | (.G,x) => (.F,GraphSlots.back x)
  | (.H,x) => (.G,x)
  | (.A,x) => (.H,κ (s x))

def wiring : Route (Eight × Point) :=
  ⟨⟨advance,undo,by rintro ⟨i,x⟩; cases i <;> cases x <;> rfl,
    by rintro ⟨i,x⟩; cases i <;> cases x <;> rfl⟩,fun i => if i.1 = .H then 1 else 0⟩

def actions (a b : Six) := along fun i => p (if (tag.toFun i).1 then b else a)

private def S : Perm Point := ⟨s,s,by intro i; cases i <;> rfl,by intro i; cases i <;> rfl⟩
private def K : Perm Point := ⟨κ,κ,by intro i; cases i <;> rfl,by intro i; cases i <;> rfl⟩
private def Z : Perm Point := ⟨z,GraphSlots.back,GraphSlots.back_z,GraphSlots.z_back⟩

private def frame (a b : Six) (i : Eight) : Perm Point :=
  let v₀ := S.comp K
  let v₁ := (permP a).comp v₀
  let v₂ := S.comp ((permP b).comp v₁)
  let v₃ := (permP b).comp v₂
  let v₄ := (Perm.mk GraphSlots.back z GraphSlots.z_back GraphSlots.back_z).comp
    (K.comp ((permP a).comp v₃))
  let v₅ := (permP a).comp v₄
  let v₆ := Z.comp ((permP b).comp v₅)
  let v₇ := (permP b).comp v₆
  match i with
  | .A => v₀ | .B => v₁ | .C => v₂ | .D => v₃
  | .E => v₄ | .F => v₅ | .G => v₆ | .H => v₇

theorem word_cost (a b : Six) :
    Cost (wiring.States (actions a b)) (cycles (U a b)) := by
  refine collapse wiring (actions a b) (U a b) .A .H next ?_ (frame a b)
    ?_ (fun _ _ => rfl) (fun i => (score _ _ i).1) (cost_U a b)
  · intro P hA h i
    have hB : P .B := h .A (by decide) hA
    have hC : P .C := h .B (by decide) hB
    have hD : P .D := h .C (by decide) hC
    have hE : P .E := h .D (by decide) hD
    have hF : P .F := h .E (by decide) hE
    have hG : P .G := h .F (by decide) hF
    have hH : P .H := h .G (by decide) hG
    cases i <;> assumption
  · intro i x; cases i <;> rfl

end Eight

#print axioms pair_cost
#print axioms Eight.word_cost
end Count.Profile.Route
