import Decode
import Fibres
import Labels

/-!
The fibre bijection of Section 188, including simultaneous relabelling.
The domain consists of the partition solutions, and the codomain consists
of all solutions of the output equation, without restrictions on R.
-/
namespace Lift

variable {I : Type}

def Partitions (H J : Perm I) (part : I → Nat) :=
  {x : Perm I // (∀ i, part (x.f i) = part i) ∧
    (∀ i, J.f i = x.f (x.f (H.f (x.f i))))}

def Solutions (C X : I → I) :=
  {R : Perm I // ∀ a, C a = R.f (R.f (X (R.f a)))}

section
variable (H J : Perm I) (part : I → Nat) (m : Nat) (hm : 0 < m)

def interleave (x : Partitions H J part) : Weave (encode H J part m hm) where
  x := x.val
  same i := by simp [encode, x.property.1]

def liftSolution (x : Partitions H J part) :
    Solutions (encode H J part m hm).C (encode H J part m hm).X.f :=
  let w := interleave H J part m hm x
  ⟨w.R, w.solves x.property.2⟩

/-- Count preservation before numbering the points. The assumption that HJ
is full is needed only for numbering. -/
theorem bijection (bound : ∀ i, part i < m) (finite : Cover I) (h : Full H.f) :
    Function.Injective (liftSolution H J part m hm) ∧
    Function.Surjective (liftSolution H J part m hm) := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply Perm.ext
    exact (interleave H J part m hm x).faithful (interleave H J part m hm y)
      (fun a => congrArg (fun r => r.val.f a) e)
  · rintro ⟨R, eq⟩
    let s := encode H J part m hm
    let b := encodeBounds H J part m hm bound
    let model := makeModel s R eq finite b (fun i => ⟨part i, rfl⟩) h
    obtain ⟨x, same, prod, first, second, black⟩ := model.decode
    have parts (i : I) : part (x.f i) = part i := by
      have e := same i
      simp only [s, encode] at e
      omega
    let y : Partitions H J part := ⟨x, parts, prod⟩
    let w := interleave H J part m hm y
    have entries : w.Entries (s.T R).f := ⟨first, second, black⟩
    exact ⟨y, Subtype.ext (entries.reconstruct eq).symm⟩

end

namespace Numbering
variable {p : Perm I} {n : Nat} (b : Numbering p n) (C : Perm I)

def relabelSolution (x : Solutions C.f p.f) : Solutions (b.table C).f physical :=
  ⟨b.table x.val, (b.conjugate C x.val).mp x.property⟩

theorem relabelBijection :
    Function.Injective (b.relabelSolution C) ∧ Function.Surjective (b.relabelSolution C) := by
  constructor
  · intro x y e
    have tables : b.table x.val = b.table y.val := congrArg Subtype.val e
    apply Subtype.ext
    apply Perm.ext
    intro i
    rw [← b.recover x.val i, ← b.recover y.val i, tables]
  · rintro ⟨R, h⟩
    have e := (b.conjugate C (b.restore R)).mpr (by simpa only [b.reprint] using h)
    exact ⟨⟨b.restore R, e⟩, Subtype.ext (Perm.ext (b.reprint R))⟩

end Numbering

section
variable [DecidableEq I] (H J : Perm I) (part : I → Nat) (m : Nat) (hm : 0 < m)
    (finite : Cover I) (a : I) (hj : Full (fun i => H.f (J.f i)))

def numberedSolution (x : Partitions H J part) :
    Solutions ((encode H J part m hm).output finite a hj).f physical :=
  let s := encode H J part m hm
  (s.numbering finite a hj).relabelSolution s.target (liftSolution H J part m hm x)

/-- Every solution of the explicit table on Fin n has exactly one preimage.
No choice of a solution is used to number the public table. -/
theorem numberedBijection (bound : ∀ i, part i < m) (h : Full H.f) :
    Function.Injective (numberedSolution H J part m hm finite a hj) ∧
    Function.Surjective (numberedSolution H J part m hm finite a hj) := by
  let s := encode H J part m hm
  obtain ⟨i₁, s₁⟩ := bijection H J part m hm bound finite h
  obtain ⟨i₂, s₂⟩ := (s.numbering finite a hj).relabelBijection s.target
  exact ⟨i₂.comp i₁, s₂.comp s₁⟩

end

#print axioms bijection
#print axioms Numbering.relabelBijection
#print axioms numberedBijection
end Lift
