import CountComplete
import ProfileScore

/-! A private third vertex on each listed edge adds one independent
label bit. The list can repeat edges in any order. -/
namespace Count.Profile
open TreeTime GraphSAT GraphSAT.Pos FourPositions GraphLabels

private def third : Colour → Colour → Colour
  | .red, .blue | .blue, .red => .yellow
  | .red, .yellow | .yellow, .red => .blue
  | _, _ => .red

private theorem nextLabel (a b : Label) (h : colour a ≠ colour b) (bit : Bool) :
    let l := chooseLabel (third (colour a) (colour b)) bit
    component l = 0 ∧ colour b ≠ colour l ∧ colour l ≠ colour a ∧ extra l = bit := by
  generalize colour a = c at h ⊢
  generalize colour b = d at h ⊢
  revert h
  cases c <;> cases d <;> cases bit <;> decide

private theorem readLabel (a b l : Label) (ha : colour a ≠ colour b)
    (hb : colour b ≠ colour l) (hc : colour l ≠ colour a) (h : component l = 0) :
    chooseLabel (third (colour a) (colour b)) (extra l) = l := by
  generalize colour a = c at ha hc ⊢
  generalize colour b = d at ha hb ⊢
  revert ha hb hc h
  cases c <;> cases d <;> cases l <;> decide

section
variable {V E I : Type} (g : E → Bool → V) (r : I → E)

def triangles (ij : I × Pos) : Bool → V ⊕ I :=
  let v := g (r ij.1)
  side (three (.inl (v false)) (.inl (v true)) (.inr ij.1)) ij.2

private def original (onto : Function.Surjective r) (x : Labelling (triangles g r)) :
    Labelling g :=
  ⟨fun v => x.val (.inl v),fun e => by
    obtain ⟨i,rfl⟩ := onto e
    exact x.property (i,left)⟩

private def add (x : Labelling g) (bits : I → Bool) : V ⊕ I → Label
  | .inl v => x.val v
  | .inr i =>
    let v := g (r i)
    chooseLabel (third (colour (x.val (v false))) (colour (x.val (v true)))) (bits i)

variable (zero : ∀ x : Labelling g, ∀ v, component (x.val v) = 0)

include zero in
private theorem add_ok (x : Labelling g) (bits : I → Bool) :
    Valid (triangles g r) (add g r x bits) := by
  rintro ⟨i,j⟩
  let a := g (r i) false
  let b := g (r i) true
  have data := nextLabel (x.val a) (x.val b) (x.property (r i)).2 (bits i)
  cases j
  · exact x.property _
  · exact ⟨(zero x b).trans data.1.symm,data.2.1⟩
  · exact ⟨data.1.trans (zero x a).symm,data.2.2.1⟩

def triangleIso (onto : Function.Surjective r)
    (zero : ∀ x : Labelling g, ∀ v, component (x.val v) = 0) :
    Iso (Labelling (triangles g r)) (Labelling g × (I → Bool)) where
  toFun x := (original g r onto x,fun i => extra (x.val (.inr i)))
  invFun x := ⟨add g r x.1 x.2,add_ok g r zero x.1 x.2⟩
  left x := by
    apply Subtype.ext
    funext v
    cases v with
    | inl v => rfl
    | inr i =>
      exact readLabel _ _ _ (x.property (i,left)).2 (x.property (i,mid)).2
        (x.property (i,right)).2 ((x.property (i,right)).1.trans (zero (original g r onto x) _))
  right x := by
    refine Prod.ext rfl (funext fun i => ?_)
    exact (nextLabel _ _ (x.1.property (r i)).2 (x.2 i)).2.2.2

end

section
variable {T : Nat} (a : Net) (r : Fin T → Edge (formula a).V (formula a).Q)
  (onto : Function.Surjective r)

abbrev Decorated := Labelling (triangles (graph (formula a).f) r)

abbrev Choices (a : Net) (T : Nat) :=
  ((Fin 6 × (Test (formula a).Q → Bool)) ×
    (Vertex (formula a).V (formula a).Q → Bool)) × (Fin T → Bool)

private def assoc {A B C : Type} : Iso ((A × B) × C) (A × B × C) :=
  ⟨fun x => (x.1.1,x.1.2,x.2),fun x => ((x.1,x.2.1),x.2.2),fun _ => rfl,fun _ => rfl⟩

def networkIso (onto : Function.Surjective r) :
    Iso (Decorated a r) (Labellings a × Choices a T) :=
  let f := (formula a).f
  let base := (colourIso f).trans
    (((paletteIso f).trans ((testsIso a).prod (Iso.refl _))).prod (Iso.refl _))
  let original := triangleIso (graph f) r onto (fun x => component_zero x.property)
  original.trans (((base.trans assoc).prod (Iso.refl _)).trans assoc)

def wire (x : Decorated a r) (v : a.V) : Bool :=
  decide (colour (x.val (.inl (lit (.inl v) false))) ≠ colour (x.val (.inl (palette mid))))

include onto in
theorem wire_eq (x : Decorated a r) (v : a.V) :
    wire a r x v = ((networkIso a r onto).toFun x).1.val v := by
  let y := original (graph (formula a).f) r onto x
  let t := ((colourIso (formula a).f).toFun y).1
  change decide (t.val (lit (.inl v) false) ≠ t.val (palette mid)) =
    decode t.val (.inl v)
  have diff : t.val (palette left) ≠ t.val (palette mid) := t.property.names.1
  rw [t.property.complement]
  cases decode t.val (.inl v) <;> simp [GraphSAT.truth,diff]

theorem choices_size (a : Net) (T : Nat) : Size (Choices a T) (6 * 2^(exponent a + T)) := by
  let f := formula a
  have n : (GraphSlots.cross f.clauses GraphSlots.bits).xs.length +
      (vertices f.vars f.clauses).xs.length = exponent a := by
    rw [GraphSlots.cross_length,vertex_count]
    change (CircuitSAT.Network.clauses a.gates).xs.length * 2 +
      (3 + 2 * a.wires.xs.length + 8 * (CircuitSAT.Network.clauses a.gates).xs.length) = _
    rw [CircuitSAT.Network.clause_count,exponent]
    omega
  rw [← n,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  have newBits := size_bits (Lift.Cover.fin T)
  rw [show (Lift.Cover.fin T).xs.length = T from List.length_ofFn] at newBits
  exact (((size_fin 6).prod (size_bits (GraphSlots.cross f.clauses GraphSlots.bits))).prod
    (size_bits (vertices f.vars f.clauses))).prod newBits

private def select {A B C : Type} (e : Iso A (B × C)) (f : A → Prop) (g : B → Prop)
    (h : ∀ x, f x ↔ g (e.toFun x).1) :
    Iso {x // f x} ({b // g b} × C) where
  toFun x := (⟨(e.toFun x.val).1,(h _).mp x.property⟩,(e.toFun x.val).2)
  invFun y := ⟨e.invFun (y.1.val,y.2), (h _).mpr (by rw [e.right]; exact y.1.property)⟩
  left x := Subtype.ext (e.left x.val)
  right y := by
    have d := e.right (y.1.val,y.2)
    have fst := congrArg Prod.fst d
    have snd := congrArg Prod.snd d
    exact Prod.ext (Subtype.ext fst) snd

include onto in
/-- The factor holds on each event on the original wire values. -/
theorem event_size (event : (a.V → Bool) → Prop) :
    Size {x : Decorated a r // event (wire a r x)}
      (card {y : Labellings a // event y.val} * (6 * 2^(exponent a + T))) := by
  have e := select (networkIso a r onto) (fun x => event (wire a r x))
    (fun y => event y.val) (fun x => by rw [funext (wire_eq a r onto x)])
  exact (((size_net a).part (fun y => event y.val)).prod (choices_size a T)).congr e.symm

def ones (L : List a.V) (v : a.V → Bool) := (L.filter v).length

include onto in
theorem histogram (L : List a.V) (j : Nat) :
    card {x : Decorated a r // ones a L (wire a r x) = j} =
      card {y : Labellings a // ones a L y.val = j} * (6 * 2^(exponent a + T)) :=
  (event_size a r onto (fun v => ones a L v = j)).eq

end
#print axioms triangleIso
#print axioms wire_eq
#print axioms choices_size
#print axioms networkIso
#print axioms event_size
#print axioms histogram
end Count.Profile
