import CountBase
import GraphSAT

/-!
Section 191. The palette and the choices at the test triangles are
independent. The assignment includes the auxiliary name of each clause.
-/
namespace Count
open GraphSAT GraphSAT.Pos FourPositions FourPositions.Colour

namespace Palette

private def colours : Fin 6 → Pos → Colour
  | 0 => three red blue yellow
  | 1 => three red yellow blue
  | 2 => three blue red yellow
  | 3 => three blue yellow red
  | 4 => three yellow red blue
  | 5 => three yellow blue red

private def rank (t : Pos → Colour) : Fin 6 :=
  match t left, t mid with
  | red, blue => 0
  | red, _ => 1
  | blue, red => 2
  | blue, _ => 3
  | yellow, red => 4
  | yellow, _ => 5

private theorem colours_ok : ∀ k, triangleOK (colours k) := by
  unfold triangleOK
  decide

private theorem rank_colours : ∀ k, rank (colours k) = k := by decide

private theorem three_eta {A : Type} (a : Pos → A) :
    three (a left) (a mid) (a right) = a := by
  funext i
  cases i <;> rfl

private theorem colours_rank (t : Pos → Colour) (h : triangleOK t) :
    colours (rank t) = t := by
  have check (x y z : Colour) (d : triangleOK (three x y z)) :
      colours (rank (three x y z)) = three x y z := by
    cases x <;> cases y <;> cases z <;> simp [triangleOK, three] at d <;> rfl
  rw [← three_eta t] at h ⊢
  exact check _ _ _ h

private def litColour (t : Pos → Colour) (b : Bool) :=
  if b then t left else t mid

-- A nonconstant triple has two majority positions. Pick one for the neutral
-- colour and put the opposite of the input at both other positions.
private def neutral (a : Pos → Bool) (b : Bool) : Pos :=
  if a left = a mid then (if b then left else mid)
  else if a left = a right then (if b then left else right)
  else if b then mid else right

private def extend (t : Pos → Colour) (a : Pos → Bool) (b : Bool) (i : Pos) : Colour :=
  if i = neutral a b then t right else litColour t (!a i)

private def choice (t : Pos → Colour) (a : Pos → Bool) (u : Pos → Colour) : Bool :=
  decide (u (neutral a true) = t right)

private theorem extend_ok (k : Fin 6) (a : Pos → Bool) (h : nae a) (b : Bool) :
    triangleOK (extend (colours k) a b) ∧
      ∀ i, extend (colours k) a b i ≠ litColour (colours k) (a i) := by
  have check : ∀ k : Fin 6, ∀ x y z b : Bool, let v := three x y z
      let t := colours k
      nae v → triangleOK (extend t v b) ∧
        extend t v b left ≠ litColour t x ∧ extend t v b mid ≠ litColour t y ∧
        extend t v b right ≠ litColour t z := by
    unfold nae triangleOK
    decide
  have d := check k (a left) (a mid) (a right) b
  simp only [three_eta] at d
  obtain ⟨ok,l,m,r⟩ := d h
  refine ⟨ok,?_⟩
  intro i
  cases i
  · exact l
  · exact m
  · exact r

private theorem choice_extend (k : Fin 6) (a : Pos → Bool) (b : Bool) :
    choice (colours k) a (extend (colours k) a b) = b := by
  have check : ∀ k : Fin 6, ∀ x y z b : Bool, let v := three x y z
      choice (colours k) v (extend (colours k) v b) = b := by decide
  simpa only [three_eta] using check k (a left) (a mid) (a right) b

private theorem extend_choice (t : Pos → Colour) (ht : triangleOK t)
    (a : Pos → Bool) (u : Pos → Colour) (hu : triangleOK u)
    (avoid : ∀ i, u i ≠ litColour t (a i)) :
    extend t a (choice t a u) = u := by
  have check (i : Pos) : ∀ k j : Fin 6, ∀ x y z : Bool, let v := three x y z
      let t := colours k
      let u := colours j
      u left ≠ litColour t x → u mid ≠ litColour t y → u right ≠ litColour t z →
        extend t v (choice t v u) i = u i := by
    cases i <;> decide
  funext i
  have d := check i (rank t) (rank u) (a left) (a mid) (a right)
  simp only [colours_rank t ht, colours_rank u hu, three_eta] at d
  exact d (avoid left) (avoid mid) (avoid right)

variable {V C : Type} (f : Formula V C)

private def draw (a : Name V C → Bool) (t : Pos → Colour) (b : Test C → Bool) :
    Vertex V C → Colour
  | .inl i => t i
  | .inr (.inl (n,j)) => litColour t (a n ^^ j)
  | .inr (.inr (q,i)) => extend t (values f a q) (b q) i

private theorem draw_input (a : Name V C → Bool) (t : Pos → Colour)
    (b : Test C → Bool) (q : Test C) (i : Pos) :
    draw f a t b (input f q i) = litColour t (values f a q i) := by
  obtain ⟨c,j⟩ := q
  cases j <;> cases i <;> try rfl
  simp [input, three, lit, draw, values]

private theorem draw_ok (a : Name V C → Bool) (h : ∀ q, nae (values f a q))
    (k : Fin 6) (b : Test C → Bool) : Proper f (draw f a (colours k) b) := by
  constructor
  · exact colours_ok k
  · intro n
    have ⟨l,m,r⟩ := colours_ok k
    cases e : a n <;>
      simp [triangleOK, pair, three, lit, palette, draw, litColour, e, l, m, r,
        Ne.symm l, Ne.symm m, Ne.symm r]
  · intro q
    exact (extend_ok k _ (h q) (b q)).1
  · intro q i
    rw [draw_input]
    exact (extend_ok k _ (h q) (b q)).2 i

private def choices (p : Vertex V C → Colour) (q : Test C) : Bool :=
  choice (p ∘ palette) (values f (decode p) q) (p ∘ corner q)

private theorem reconstruct (p : Vertex V C → Colour) (h : Proper f p) :
    draw f (decode p) (colours (rank (p ∘ palette))) (choices f p) = p := by
  rw [colours_rank _ h.names]
  funext v
  rcases v with (i | (⟨n,j⟩ | ⟨q,i⟩))
  · rfl
  · exact (h.complement n j).symm
  · have avoid (j : Pos) : p (corner q j) ≠ truth p (values f (decode p) q j) := by
      rw [← h.inputs q j]
      exact h.avoid q j
    exact congrFun (extend_choice _ h.names _ _ (h.tris q) avoid) i

private theorem decode_draw (a : Name V C → Bool) (k : Fin 6) (b : Test C → Bool) :
    decode (draw f a (colours k) b) = a := by
  funext n
  cases e : a n <;>
    simp [decode, lit, palette, draw, litColour, e, Ne.symm (colours_ok k).1]

private theorem choices_draw (a : Name V C → Bool) (k : Fin 6) (b : Test C → Bool) :
    choices f (draw f a (colours k) b) = b := by
  funext q
  unfold choices
  rw [decode_draw]
  exact choice_extend k (values f a q) (b q)

end Palette

open Palette

/-- Every valid assignment of the original and auxiliary names gives six
palettes and one independent bit at each of the two tests of every clause. -/
def paletteIso {V C : Type} (f : Formula V C) :
    Iso {p : Vertex V C → Colour // Proper f p}
      ({a : Name V C → Bool // ∀ q, nae (values f a q)} × (Fin 6 × (Test C → Bool))) where
  toFun p := (⟨decode p.val, p.property.tests⟩, rank (p.val ∘ palette), choices f p.val)
  invFun x := ⟨draw f x.1.val (colours x.2.1) x.2.2, draw_ok f _ x.1.property _ _⟩
  left p := Subtype.ext (reconstruct f _ p.property)
  right x := Prod.ext (Subtype.ext (decode_draw f x.1.val x.2.1 x.2.2))
    (Prod.ext (rank_colours x.2.1) (choices_draw f x.1.val x.2.1 x.2.2))

#print axioms paletteIso

end Count
