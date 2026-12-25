import Tracks

/-! Local black-point roles and boundary pairing, Sections 183-184.
A role is the colour of the next point. Reversing time exchanges
the roles B and F, and keeps G. -/
namespace Tracks

open Boundary Boundary.Colour

def flip : Colour → Colour
  | B => B
  | F => G
  | G => F

def dual : Colour → Colour
  | B => F
  | F => B
  | G => G

structure Frame (α : Type) where
  a : Side α
  b : Side α
  left : ∀ i, b.t (a.t i) = i
  right : ∀ i, a.t (b.t i) = i
  rev : ∀ i, b.col i = flip (a.col i)
  link : ∀ i, a.C i = a.t (a.t (b.C (a.t i)))
  firstA : ∀ i, a.col i = B → a.col (a.C i) = G
  firstB : ∀ i, b.col i = B → b.col (b.C i) = G

variable {α : Type}

def Side.role (s : Side α) (k : Colour) (i : α) : Prop :=
  s.col i = B ∧ s.col (s.t i) = k

namespace Frame
variable (s : Frame α)

def swap : Frame α where
  a := s.b
  b := s.a
  left := s.right
  right := s.left
  rev i := by rw [s.rev]; cases s.a.col i <;> rfl
  link i := by rw [s.link, s.right, s.left, s.left]
  firstA := s.firstB
  firstB := s.firstA

theorem roleRev {i : α} {k : Colour} (h : s.a.role k i) : s.b.role (dual k) i := by
  obtain ⟨hb,rfl⟩ := h
  have w := s.a.win (s.b.t i)
  rw [s.right, hb] at w
  have u := s.b.noGBG (i := s.a.t i)
  rw [s.left, s.rev, s.rev, s.rev,hb] at u
  have v := s.a.noGBG (i := s.b.t i)
  rw [s.right,hb] at v
  constructor
  · rw [s.rev,hb]; rfl
  · rw [s.rev]
    cases j : s.a.col (s.b.t i) <;> cases k : s.a.col (s.a.t i) <;>
      first | rfl | simp [j,k,flip,tight] at u v w
    exact False.elim (by have z := s.a.afterLast j (by rw [s.right,hb]); rw [s.right,k] at z; exact nomatch z.1)

theorem head {g : α} (gg : s.a.col g = G) (gb : s.a.col (s.a.t g) = B) :
    s.a.role G (s.a.C g) := by
  have f : s.a.col (s.b.C (s.a.t g)) = F := by
    have hh := s.firstB (s.a.t g) (by rw [s.rev,gb]; rfl)
    rw [s.rev] at hh
    cases z : s.a.col (s.b.C (s.a.t g)) <;> simp [z,flip] at hh ⊢
  have hh := s.a.last _ gg gb
  have prev : s.a.col (s.b.t (s.a.C g)) = F := by
    have w := s.a.win (s.b.C (s.a.t g))
    rw [← s.link, hh, f] at w
    rw [s.link, s.left]
    cases z : s.a.col (s.a.t (s.b.C (s.a.t g))) <;> first | rfl | simp [tight,z] at w
    exact False.elim (s.a.noFG f z)
  have h := s.swap.roleRev (i := s.a.C g) (k := G)
    ⟨by change s.b.col _ = _; rw [s.rev,hh]; rfl,
     by change s.b.col (s.b.t _) = _; rw [s.rev,prev]; rfl⟩
  exact h

theorem second {i y : α} (h : s.a.role G i)
    (hy : s.a.C y = s.a.t (s.a.t i)) :
    s.a.role F y ∧ s.b.C (s.a.t y) = i := by
  have by' := s.a.origins h.1 h.2 (.inr hy)
  rw [s.link] at hy
  have e := s.a.inj (s.a.inj hy)
  have f : s.a.col (s.a.t y) = F := by
    cases k : s.a.col (s.a.t y) with
    | F => rfl
    | G =>
      have u := s.b.fixed (s.a.t y) (by rw [s.rev,k]; rfl)
      rw [u] at e
      rw [e,h.1] at k
      contradiction
    | B =>
      have u := s.firstB (s.a.t y) (by rw [s.rev,k]; rfl)
      rw [e,s.rev,h.1] at u
      contradiction
  exact ⟨⟨by',f⟩,e⟩

theorem first {i y : α} (h : s.a.role G i) (hy : s.a.C y = s.a.t i) :
    s.a.role B y ∧ s.b.C (s.a.t y) = s.b.t i := by
  have by' := s.a.origins h.1 h.2 (.inl hy)
  rw [s.link] at hy
  have e : s.b.C (s.a.t y) = s.b.t i := by
    rw [← s.a.inj hy, s.left]
  have gg : s.b.col (s.b.C (s.a.t y)) = G := by rw [e]; exact (s.roleRev h).2
  have f : s.a.col (s.a.t y) = B := by
    cases k : s.a.col (s.a.t y) with
    | B => rfl
    | G =>
      have u := s.b.fixed (s.a.t y) (by rw [s.rev,k]; rfl)
      rw [u,s.rev,k] at gg
      contradiction
    | F =>
      have u := s.b.last (s.a.t y) (by rw [s.rev,k]; rfl)
        (by rw [s.left, s.rev, by']; rfl)
      rw [u] at gg
      contradiction
  exact ⟨⟨by',f⟩,e⟩

theorem locate1 {z : α} (hz : s.a.role B z) :
    ∃ i, s.a.role G i ∧ s.a.C z = s.a.t i := by
  let v := s.b.C (s.a.t z)
  have f : s.a.col v = F := by
    have e := s.firstB (s.a.t z) (by rw [s.rev,hz.2]; rfl)
    change s.b.col v = G at e
    rw [s.rev] at e
    cases h : s.a.col v <;> simp [h,flip] at e ⊢
  have g : s.a.col (s.a.t (s.a.t v)) = G := by
    unfold v
    rw [← s.link]
    exact s.firstA _ hz.1
  refine ⟨_, ⟨?_,g⟩,s.link z⟩
  cases h : s.a.col (s.a.t v) with
  | B => rfl
  | G => exact False.elim (s.a.noFG f h)
  | F => exact False.elim (s.a.noFG h g)

theorem locate2 {d : α} (hd : s.a.role F d) :
    ∃ i, s.a.role G i ∧ s.a.C d = s.a.t (s.a.t i) := by
  let v := s.b.C (s.a.t d)
  have b : s.a.col v = B := by
    have e := s.b.last (s.a.t d) (by rw [s.rev,hd.2]; rfl)
      (by rw [s.left,s.rev,hd.1]; rfl)
    change s.b.col v = B at e
    rw [s.rev] at e
    cases h : s.a.col v <;> simp [h,flip] at e ⊢
  have g : s.a.col (s.a.t (s.a.t v)) = G := by
    unfold v
    rw [← s.link]
    exact s.firstA _ hd.1
  refine ⟨v, ⟨b,?_⟩,s.link d⟩
  have w := s.a.win v
  cases h : s.a.col (s.a.t v) with
  | G => rfl
  | B => simp [tight,b,h,g] at w
  | F => exact False.elim (s.a.noFG h g)

def width (i : α) := s.a.len (s.a.C i)
def ret (i : α) := s.a.dest (s.a.C i)

theorem gather {i z d : α} (hi : s.a.role G i)
    (ez : s.a.C z = s.a.t i) (ed : s.a.C d = s.a.t (s.a.t i)) :
    ∃ g, s.a.col g = G ∧ s.a.col (s.a.t g) = B ∧
      s.a.Ends (s.width z) (s.width d) (s.width i) (s.ret z) (s.ret d) (s.ret i) g := by
  unfold width ret
  rw [ez,ed,s.a.law i hi.2]
  exact s.a.finish _ (s.a.start hi.1 hi.2).1

theorem uniform (w : ∀ i, s.a.col i = B → s.width i = s.a.L)
    {i : α} (hi : s.a.role G i) :
    ∃ g, s.a.col g = G ∧ s.a.col (s.a.t g) = B ∧
      s.a.dest (s.a.t i) = s.a.t g ∧
      s.a.dest (s.a.t (s.a.t i)) = s.a.t (s.a.t g) ∧ s.ret i = s.a.C g := by
  obtain ⟨z,ez⟩ := s.a.pred (s.a.t i)
  obtain ⟨d,ed⟩ := s.a.pred (s.a.t (s.a.t i))
  obtain ⟨g,gg,gb,en⟩ := s.gather hi ez ed
  rw [w i hi.1,w z (s.first hi ez).1.1,w d (s.second hi ed).1.1] at en
  refine ⟨g,gg,gb,?_⟩
  rw [← ed, ← ez]
  rcases en with ⟨_,_,u⟩ | ⟨e,_⟩ | ⟨_,e,_⟩
  · exact u
  · omega
  · omega

theorem preserve (w : ∀ i, s.a.col i = B → s.width i = s.a.L)
    {x : α} {k : Colour} (hx : s.a.role k x) : s.a.role k (s.ret x) := by
  cases k with
  | G =>
    obtain ⟨g,gg,gb,_,_,e⟩ := s.uniform w hx
    rw [e]; exact s.head gg gb
  | B =>
    obtain ⟨i,hi,ez⟩ := s.locate1 hx
    obtain ⟨g,gg,gb,e,_⟩ := s.uniform w hi
    unfold ret
    rw [ez,e]
    exact ⟨gb,(s.a.afterLast gg gb).1⟩
  | F =>
    obtain ⟨i,hi,ed⟩ := s.locate2 hx
    obtain ⟨g,gg,gb,_,e,_⟩ := s.uniform w hi
    unfold ret
    rw [ed,e]
    exact s.a.afterLast gg gb

-- The two reverse tracks are recovered from the original pointwise
-- pairing, even when their ends belong to different runs.
theorem bridge (w : ∀ i, s.b.col i = B → s.swap.width i = s.b.L)
    (loop : ∀ i, s.a.role G i → s.swap.ret i = i)
    (loopD : ∀ i, s.a.role F i → s.swap.ret i = i)
    (cinj : Function.Injective s.a.C) {i z d : α}
    (hi : s.a.role G i) (ez : s.a.C z = s.a.t i)
    (ed : s.a.C d = s.a.t (s.a.t i)) :
    s.swap.ret (s.a.t z) = d ∧
    ∀ g, s.a.C g = i → s.swap.ret (s.a.t g) = z := by
  obtain ⟨f,_,_,e1,e2,e3⟩ := s.swap.uniform w (s.roleRev hi)
  change s.swap.ret i = s.b.C f at e3
  rw [loop _ hi] at e3
  have td : s.b.t f = d := by
    apply cinj
    rw [ed, s.link, s.right, ← e3]
  have ed' : s.swap.ret (s.a.t z) = d := by
    change s.b.dest (s.b.C (s.a.t z)) = d
    rw [(s.first hi ez).2]
    exact e1.trans td
  have tz : s.b.t d = z := by
    have hz := (s.first hi ez).1
    have rd : s.a.role F (s.a.t z) := by
      have hh := s.roleRev hz
      have g : s.a.col (s.b.t z) = G := by
        have h' : s.b.col (s.b.t z) = F := hh.2
        rw [s.rev] at h'
        cases v : s.a.col (s.b.t z) <;> simp [v,flip] at h' ⊢
      have aft := s.a.afterLast g (by rw [s.right]; exact hz.1)
      rw [s.right] at aft
      exact aft
    rw [loopD _ rd] at ed'
    rw [← ed', s.left]
  constructor
  · exact ed'
  · intro g eg
    have aux : s.b.C (s.a.t g) = s.b.t (s.b.t i) := by rw [← eg,s.link,s.left,s.left]
    change s.b.dest (s.b.C (s.a.t g)) = z
    rw [aux]
    exact e2.trans ((congrArg s.b.t td).trans tz)

#print axioms gather
#print axioms preserve
#print axioms bridge
end Frame
end Tracks
