import Pairing
import Sides

/-! Reconstruction on the actual chart of Section 178. The internal
roles G, F, B correspond respectively to alpha, delta, zeta. -/
namespace Lift

open Boundary Boundary.Colour Tracks Point

variable {I : Type} {s : Chart I}

-- Only public width, return, and colour facts are needed in this file.
structure Model (s : Chart I) where
  fr : Frame (Point s)
  col : fr.a.col = s.colour
  pub : fr.a.C = s.C
  green : fr.a.len = s.greenLen
  endG : fr.a.dest = s.greenDest
  white : fr.b.C = s.backE
  whiteLen : fr.b.len = s.whiteLen
  endF : fr.b.dest = s.whiteDest
  base : fr.b.L = s.L
  spacing : ∀ i, ∃ k, s.h i = s.L + 4*k
  orbit : Full s.H.f

def makeModel (s : Chart I) (R : Perm (Point s))
    (eq : ∀ a, s.C a = R.f (R.f (s.X.f (R.f a)))) (finite : Cover I)
    (bounds : Bounds s) (spacing : ∀ i, ∃ k, s.h i = s.L + 4*k)
    (orbit : Full s.H.f) : Model s where
  fr := {
    a := s.greenSide R eq finite bounds
    b := s.whiteSide R eq finite bounds
    left := (s.T R).left
    right := (s.T R).right
    rev := by intro i; change flipColour (s.colour i) = flip (s.colour i)
              cases s.colour i <;> rfl
    link := s.pairing R eq
    firstA := s.fromC
    firstB := by
      intro i
      change flipColour (s.colour i) = B → flipColour (s.colour (s.backE i)) = G
      have h := s.fromD i
      cases c : s.colour i <;> simp [flipColour]
      rw [h c]
  }
  col := rfl
  pub := rfl
  green := rfl
  endG := rfl
  white := rfl
  whiteLen := rfl
  endF := rfl
  base := rfl
  spacing := spacing
  orbit := orbit

namespace Model
variable (m : Model s)

theorem whiteUniform (i : Point s) (h : m.fr.b.col i = B) :
    m.fr.swap.width i = m.fr.b.L := by
  change m.fr.b.len (m.fr.b.C i) = _
  rw [m.whiteLen,m.white,m.base]
  rw [m.fr.rev,m.col] at h
  have := s.whitePos
  cases i <;> first | contradiction | simp [Chart.whiteLen,Chart.backE]; omega

theorem blackCases {x : Point s} (h : m.fr.a.col x = B) :
    (∃ i, x = A i) ∨ (∃ i, x = D i) ∨ (∃ i, x = Z i) := by
  rw [m.col] at h
  cases x <;> first | contradiction | simp

theorem widthA (i : I) : m.fr.width (A i) = s.h i := by
  unfold Frame.width; rw [m.green,m.pub]; rfl
theorem widthD (i : I) : m.fr.width (D i) = s.h i := by
  unfold Frame.width; rw [m.green,m.pub]; rfl
theorem widthZ (i : I) : m.fr.width (Z i) = s.h i + 1 := by
  unfold Frame.width; rw [m.green,m.pub]; rfl
theorem retA (i : I) : m.fr.ret (A i) = D i := by
  unfold Frame.ret; rw [m.endG,m.pub]; rfl
theorem retD (i : I) : m.fr.ret (D i) = Z i := by
  unfold Frame.ret; rw [m.endG,m.pub]; rfl
theorem retZ (i : I) : m.fr.ret (Z i) = A (s.J.f i) := by
  unfold Frame.ret; rw [m.endG,m.pub]; rfl
theorem backA (i : I) : m.fr.swap.ret (A i) = A i := by
  change m.fr.b.dest (m.fr.b.C _) = _; rw [m.endF,m.white]; rfl
theorem backD (i : I) : m.fr.swap.ret (D i) = D i := by
  change m.fr.b.dest (m.fr.b.C _) = _; rw [m.endF,m.white]; rfl
theorem backZ (i : I) : m.fr.swap.ret (Z i) = Z (s.H.f i) := by
  change m.fr.b.dest (m.fr.b.C _) = _; rw [m.endF,m.white]; rfl

theorem allZ {k : Colour} {i : I} (h : m.fr.a.role k (Z i)) (j : I) :
    m.fr.a.role k (Z j) := by
  refine m.orbit (fun l => m.fr.a.role k (Z l)) ?_ i j h
  intro l hl
  have r := m.fr.swap.preserve m.whiteUniform (m.fr.roleRev hl)
  have f := m.fr.swap.roleRev r
  change m.fr.a.role (dual (dual k)) (m.fr.swap.ret (Z l)) at f
  rw [m.backZ] at f
  cases k <;> exact f

theorem shorter {x : Point s} {k l : Colour} {i : I}
    (h : m.fr.a.role k (Z i)) (hx : m.fr.a.role l x) (ne : k ≠ l) :
    ∃ n, m.fr.width x = s.L + 4*n := by
  rcases m.blackCases hx.1 with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [m.widthA]; exact m.spacing j
  · rw [m.widthD]; exact m.spacing j
  · exact False.elim (ne ((m.allZ h j).2.symm.trans hx.2))

theorem lengths {x z d : Point s} (h : m.fr.a.role G x)
    (ez : m.fr.a.C z = m.fr.a.t x) (ed : m.fr.a.C d = m.fr.a.t (m.fr.a.t x)) :
    Tracks.Side.Balanced (m.fr.width z) (m.fr.width d) (m.fr.width x) := by
  unfold Frame.width
  rw [ed,ez,m.fr.a.law _ h.2]
  exact m.fr.a.balanced _ (m.fr.a.start h.1 h.2).1

theorem roleZ (i : I) : m.fr.a.role B (Z i) := by
  have orig : m.fr.a.col (Z i) = B := by rw [m.col]; rfl
  obtain ⟨n,hn⟩ := m.spacing i
  cases k : m.fr.a.col (m.fr.a.t (Z i)) with
  | B => exact ⟨orig,k⟩
  | G =>
    have h : m.fr.a.role G (Z i) := ⟨orig,k⟩
    obtain ⟨d,ed⟩ := m.fr.a.pred (m.fr.a.t (m.fr.a.t (Z i)))
    obtain ⟨z,ez⟩ := m.fr.a.pred (m.fr.a.t (Z i))
    obtain ⟨j,hj⟩ := m.shorter h (m.fr.second h ed).1 (by decide)
    have l := m.lengths h ez ed
    unfold Tracks.Side.Balanced at l
    rw [m.widthZ] at l
    omega
  | F =>
    have h : m.fr.a.role F (Z i) := ⟨orig,k⟩
    obtain ⟨x,hx,ed⟩ := m.fr.locate2 h
    obtain ⟨z,ez⟩ := m.fr.a.pred (m.fr.a.t x)
    obtain ⟨j,hj⟩ := m.shorter h (m.fr.first hx ez).1 (by decide)
    have l := m.lengths hx ez ed
    unfold Tracks.Side.Balanced at l
    rw [m.widthZ] at l
    omega

theorem short {x : Point s} {k : Colour} (hx : m.fr.a.role k x) (ne : k ≠ B) :
    ∃ n, m.fr.width x = s.L + 4*n := by
  rcases m.blackCases hx.1 with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [m.widthA]; exact m.spacing j
  · rw [m.widthD]; exact m.spacing j
  · exact False.elim (ne (hx.2.symm.trans (m.roleZ j).2))

theorem roleA (i : I) : m.fr.a.role G (A i) := by
  let j := s.J.g i
  obtain ⟨x,hx,ez⟩ := m.fr.locate1 (m.roleZ j)
  obtain ⟨d,ed⟩ := m.fr.a.pred (m.fr.a.t (m.fr.a.t x))
  obtain ⟨n,hn⟩ := m.short (m.fr.second hx ed).1 (by decide)
  obtain ⟨p,hp⟩ := m.spacing j
  obtain ⟨g,gg,gb,en⟩ := m.fr.gather hx ez ed
  have h : m.fr.ret (Z j) = m.fr.a.C g := by
    rcases en with ⟨u,_⟩ | ⟨_,_,u,_⟩ | ⟨u,_⟩
    · rw [m.widthZ] at u; omega
    · exact u
    · rw [m.widthZ] at u; omega
  rw [m.retZ,show s.J.f j = i from s.J.right i] at h
  rw [h]; exact m.fr.head gg gb

theorem notHeadD (i : I) (h : m.fr.a.role G (D i)) : False := by
  obtain ⟨d,ed⟩ := m.fr.a.pred (m.fr.a.t (m.fr.a.t (D i)))
  obtain ⟨z,ez⟩ := m.fr.a.pred (m.fr.a.t (D i))
  obtain ⟨g,gg,gb,en⟩ := m.fr.gather h ez ed
  have hz := (m.roleZ i).2
  rw [m.retD] at en
  rcases en with ⟨_,_,_,_,u⟩ | ⟨_,_,_,_,u⟩ | ⟨_,u,_⟩
  · rw [u,(m.fr.head gg gb).2] at hz; contradiction
  · rw [u,(m.fr.a.afterLast gg gb).2] at hz; contradiction
  · obtain ⟨p,hp⟩ := m.short (m.fr.second h ed).1 (by decide)
    obtain ⟨q,hq⟩ := m.spacing i
    rw [m.widthD] at u; omega

theorem roleD (i : I) : m.fr.a.role F (D i) := by
  have h := m.roleA i
  obtain ⟨d,ed⟩ := m.fr.a.pred (m.fr.a.t (m.fr.a.t (A i)))
  obtain ⟨z,ez⟩ := m.fr.a.pred (m.fr.a.t (A i))
  obtain ⟨g,gg,gb,en⟩ := m.fr.gather h ez ed
  rw [m.retA] at en
  rcases en with ⟨_,_,_,_,u⟩ | ⟨_,_,_,_,u⟩ | ⟨_,u,_⟩
  · exact False.elim (m.notHeadD i (by rw [u]; exact m.fr.head gg gb))
  · rw [u]; exact m.fr.a.afterLast gg gb
  · obtain ⟨p,hp⟩ := m.short (m.fr.second h ed).1 (by decide)
    obtain ⟨q,hq⟩ := m.spacing i
    rw [m.widthA] at u; omega

theorem loop {i : Point s} {k : Colour} (h : m.fr.a.role k i) (ne : k ≠ B) :
    m.fr.swap.ret i = i := by
  rcases m.blackCases h.1 with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact m.backA _
  · exact m.backD _
  · exact False.elim (ne (h.2.symm.trans (m.roleZ _).2))

theorem starts (i : I) : ∃ w u : I, m.fr.a.C (Z w) = m.fr.a.t (A i) ∧
    m.fr.a.C (D u) = m.fr.a.t (m.fr.a.t (A i)) := by
  obtain ⟨d,ed⟩ := m.fr.a.pred (m.fr.a.t (m.fr.a.t (A i)))
  obtain ⟨z,ez⟩ := m.fr.a.pred (m.fr.a.t (A i))
  have hd := (m.fr.second (m.roleA i) ed).1
  have hz := (m.fr.first (m.roleA i) ez).1
  have dz : ∃ j, d = D j := by
    rcases m.blackCases hd.1 with ⟨j,rfl⟩ | e | ⟨j,rfl⟩
    · exact nomatch hd.2.symm.trans (m.roleA j).2
    · exact e
    · exact nomatch hd.2.symm.trans (m.roleZ j).2
  obtain ⟨j,rfl⟩ := dz
  rcases m.blackCases hz.1 with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact nomatch hz.2.symm.trans (m.roleA k).2
  · exact nomatch hz.2.symm.trans (m.roleD k).2
  · exact ⟨k,j,ez,ed⟩

#print axioms roleA
#print axioms roleD
#print axioms roleZ
#print axioms starts

theorem adjacent (j : I) : ∃ k, m.fr.a.t (Z j) = D k := by
  have b := m.roleZ j
  have w := m.fr.a.win (Z j)
  have f : m.fr.a.col (m.fr.a.t (m.fr.a.t (Z j))) = F := by
    cases t : m.fr.a.col (m.fr.a.t (m.fr.a.t (Z j))) <;>
      first | rfl | simp [tight,b.1,b.2,t] at w
  rcases m.blackCases b.2 with ⟨i,e⟩ | h | ⟨i,e⟩
  · rw [e,(m.roleA i).2] at f; contradiction
  · exact h
  · rw [e,(m.roleZ i).2] at f; contradiction

theorem endpoints {i w u : I}
    (ez : m.fr.a.C (Z w) = m.fr.a.t (A i))
    (ed : m.fr.a.C (D u) = m.fr.a.t (m.fr.a.t (A i))) :
    s.h u = s.h i ∧ m.fr.a.t (Z u) = D i ∧ m.fr.a.t (Z w) = D u ∧
    ∃ g, m.fr.a.C g = A (s.J.f w) ∧ m.fr.a.t g = Z u := by
  obtain ⟨g,gg,gb,en⟩ := m.fr.gather (m.roleA i) ez ed
  have z := m.widthZ w
  rw [z,m.widthA,m.widthD,m.retA,m.retD,m.retZ] at en
  obtain ⟨n,hn⟩ := m.spacing w
  obtain ⟨k,hk⟩ := m.spacing u
  rcases en with ⟨e,_⟩ | ⟨_,eq,left,mid,right⟩ | ⟨e,_⟩
  · omega
  · have cinj : Function.Injective m.fr.a.C := by rw [m.pub]; exact s.target.inj
    have e := (m.fr.bridge m.whiteUniform
      (fun _ h => m.loop h (by decide)) (fun _ h => m.loop h (by decide))
      cinj (m.roleA i) ez ed).1
    obtain ⟨d,h⟩ := m.adjacent w
    rw [h] at e
    rw [m.backD] at e
    exact ⟨eq, by rw [mid,right], h.trans e, g, left.symm, mid.symm⟩
  · omega

theorem decode :
    ∃ x : Perm I, (∀ i, s.h (x.f i) = s.h i) ∧
      (∀ i, s.J.f i = x.f (x.f (s.H.f (x.f i)))) ∧
      (∀ i, m.fr.a.t (A i) = s.C (Z (x.g (x.g i)))) ∧
      (∀ i, m.fr.a.t (m.fr.a.t (A i)) = s.C (D (x.g i))) ∧
      (∀ i, m.fr.a.t (Z i) = D (x.f i)) := by
  let w (i : I) := Classical.choose (m.starts i)
  have hw (i : I) := Classical.choose_spec (m.starts i)
  let u (i : I) := Classical.choose (hw i)
  have first (i : I) : m.fr.a.C (Z (w i)) = m.fr.a.t (A i) :=
    (Classical.choose_spec (hw i)).1
  have second (i : I) : m.fr.a.C (D (u i)) = m.fr.a.t (m.fr.a.t (A i)) :=
    (Classical.choose_spec (hw i)).2
  have last (i : I) := m.endpoints (first i) (second i)
  let p (i : I) := Classical.choose (m.adjacent i)
  have tp (i : I) : m.fr.a.t (Z i) = D (p i) := Classical.choose_spec (m.adjacent i)
  have pu (i : I) : p (u i) = i := Point.D.inj ((tp (u i)).symm.trans (last i).2.1)
  have up (i : I) : u (p i) = i :=
    Point.Z.inj (m.fr.a.inj (((last (p i)).2.1).trans (tp i).symm))
  have ww (i : I) : w i = u (u i) :=
    Point.Z.inj (m.fr.a.inj ((last i).2.2.1.trans (last (u i)).2.1.symm))
  have cinj : Function.Injective m.fr.a.C := by rw [m.pub]; exact s.target.inj
  have H (i : I) : s.H.f (u i) = w (s.J.f (w i)) := by
    obtain ⟨g,cg,tg⟩ := (last i).2.2.2
    have e := (m.fr.bridge m.whiteUniform
      (fun _ h => m.loop h (by decide)) (fun _ h => m.loop h (by decide))
      cinj (m.roleA _) (first _) (second _)).2 g cg
    rw [tg,m.backZ] at e
    exact Point.Z.inj e
  refine ⟨⟨p,u,up,pu⟩, ?_, ?_, ?_, ?_, tp⟩
  · intro i
    have e := (last (p i)).1
    rw [up] at e
    exact e.symm
  · intro i
    change s.J.f i = p (p (s.H.f (p i)))
    have e := H (p (p i))
    simp only [ww,up] at e
    rw [e,pu,pu]
  · intro i
    have e := first i
    rw [m.pub,ww] at e
    exact e.symm
  · intro i
    have e := second i
    rw [m.pub] at e
    exact e.symm

#print axioms decode
end Model

theorem reverse (H J : Perm I) (part : I → Nat) (m : Nat) (hm : 0 < m)
    (bound : ∀ i, part i < m) (finite : Cover I) (h : Full H.f)
    (R : Perm (Point (encode H J part m hm)))
    (eq : ∀ i, (encode H J part m hm).C i =
      R.f (R.f ((encode H J part m hm).X.f (R.f i)))) :
    ∃ x : Perm I, (∀ i, part (x.f i) = part i) ∧
      (∀ i, J.f i = x.f (x.f (H.f (x.f i)))) := by
  let s := encode H J part m hm
  let b := encodeBounds H J part m hm bound
  let model := makeModel s R eq finite b (fun i => ⟨part i,rfl⟩) h
  obtain ⟨x, same, prod, _⟩ := model.decode
  refine ⟨x,?_,prod⟩
  intro i
  have e := same i
  simp only [s,encode] at e
  omega

#print axioms reverse
end Lift
