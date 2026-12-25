import ProfileConstruction
import ProfilePolynomials
import ProfileGenus

/-! A coefficientwise statement about the entire physical fibre.
The empty polynomial, internal gaps and all trailing zeros are included. -/
namespace Count.Profile
open TreeTime

abbrev Level (t : Reduction.Target) (j : Nat) :=
  {x : Fibre t // genus t.table x.val = j}

noncomputable def coeff (t : Reduction.Target) (j : Nat) := card (Level t j)

theorem coeff_size (t : Reduction.Target) (j : Nat) : Size (Level t j) (coeff t j) :=
  ((rows_size _).congr (printedIso t)).part _

theorem absent {t : Reduction.Target} {j : Nat} (h : ∀ _ : Level t j, False) :
    coeff t j = 0 :=
  Size.eq (A := Level t j) ⟨⟨[],by simp,fun x => (h x).elim⟩,rfl⟩

theorem coeff_cap (t : Reduction.Target) (j : Nat) (lt : t.degree < j) : coeff t j = 0 := by
  apply absent
  intro x
  have bal := genus_exact t.positive t.table x.val
  rw [x.property] at bal
  omega

def Shifted (t : Reduction.Target) (A B : Nat) (q : Nat → Nat) : Prop :=
  (∀ j, j < B → coeff t j = 0) ∧ (∀ j, coeff t (B+j) = A * q j)

theorem Shifted.at_index {t : Reduction.Target} {A B : Nat} {q : Nat → Nat}
    (h : Shifted t A B q) (i : Nat) :
    coeff t i = if i < B then 0 else A * q (i-B) := by
  split
  · exact h.1 _ ‹_›
  · have eq := h.2 (i-B)
    rwa [Nat.add_sub_of_le (by omega : B ≤ i)] at eq

noncomputable def counts (a : Net) (L : List a.V) (j : Nat) :=
  card {y : Labellings a // ones a L y.val = j}

def multiplier (a : Net) (L : List a.V) := 6 * 2^(exponent a + markCount a L)

theorem multiplier_pos (a : Net) (L : List a.V) : 0 < multiplier a L :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem from_map {a : Net} {L : List a.V} (M : Marks a L) (size : M.T = markCount a L)
    (t : Reduction.Target) (B : Nat) (e : Iso (Decorated a M.r) (Fibre t))
    (ok : ∀ y, genus t.table (e.toFun y).val = B + ones a L (wire a M.r y)) :
    Shifted t (multiplier a L) B (counts a L) := by
  constructor
  · intro j lt
    apply absent
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := e.surj x
    rw [ok] at hx
    omega
  · intro j
    have same (y : Decorated a M.r) :
        genus t.table (e.toFun y).val = B + j ↔ ones a L (wire a M.r y) = j := by
      rw [ok]
      omega
    let m : Iso {y : Decorated a M.r // ones a L (wire a M.r y) = j} (Level t (B+j)) :=
      ⟨fun y => ⟨e.toFun y.val,(same y.val).mpr y.property⟩,
       fun x => ⟨e.invFun x.val,(same _).mp (by rw [e.right]; exact x.property)⟩,
       fun y => Subtype.ext (e.left y.val),fun x => Subtype.ext (e.right x.val)⟩
    unfold multiplier
    rw [← size,Nat.mul_comm]
    exact ((event_size a M.r M.onto (fun v => ones a L v = j)).congr m).eq

/-- A single target counts every score with the same positive factor.
This is a size bound and a bijective construction, independent of any
running-time claim about the algorithms for finding the wiring. -/
theorem network_realization (a : Net) (L : List a.V) :
    ∃ (t : Reduction.Target) (B : Nat),
      t.degree ≤ 612 * (6024*markCount a L) * (6024*markCount a L) ∧
      Shifted t (multiplier a L) B (counts a L) := by
  obtain ⟨M,size⟩ := marks_exists a L
  obtain ⟨t,B,e,bound,h⟩ := construction M
  exact ⟨t,B,by rwa [← size],from_map M size t B e h⟩

/-- Every dense coefficient list over the naturals, in increasing
degree, is realized up to one positive integer factor and a shift. -/
theorem realization (Q : List Nat) :
    ∃ (t : Reduction.Target) (A B : Nat), 0 < A ∧
      ∀ i, coeff t i = if i < B then 0 else A * (Q[i-B]?).getD 0 := by
  obtain ⟨a,L,h⟩ := polynomials Q
  obtain ⟨t,B,_,ok⟩ := network_realization a L
  refine ⟨t,_,B,multiplier_pos a L,fun i => ?_⟩
  rw [ok.at_index,counts,h]

#print axioms coeff_size
#print axioms coeff_cap
#print axioms from_map
#print axioms network_realization
#print axioms realization
end Count.Profile
