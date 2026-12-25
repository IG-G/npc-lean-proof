import ProfileParity
import ProfileBinary
import ProfilePlain

/-! Quadratic degree in the bit length of the dense list, with either
parity of a positive shift. The multiplier is the same for both parities. -/
namespace Count.Profile
open TreeTime

theorem edges_eq (a : Net) (L : List a.V) :
    markCount a L = 3 + 3*a.wires.xs.length + 45*a.gates.xs.length + 2*L.length := by
  rw [markCount_eq]
  change 3 + 3*a.wires.xs.length + 15*(CircuitSAT.Network.clauses a.gates).xs.length +
    2*L.length = _
  rw [CircuitSAT.Network.clause_count]
  omega

def power (Q : List Nat) := exponent (binaryNet Q) + markCount (binaryNet Q) (binaryMarks Q)

theorem dense_bounds (Q : List Nat) :
    markCount (binaryNet Q) (binaryMarks Q) ≤ 96 + 380*binaryLength Q ∧
    power Q ≤ 161 + 632*binaryLength Q := by
  have len : Q.length ≤ binaryLength Q := by
    unfold binaryLength
    induction Q with
    | nil => simp
    | cons i Q ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons]
      omega
  obtain ⟨w,g,k⟩ := binary_size Q
  unfold power exponent
  rw [edges_eq]
  omega

theorem degreeCap_mono {s t : Nat} (h : s ≤ t) : degreeCap s ≤ degreeCap t :=
  let step := Nat.add_le_add_right (Nat.mul_le_mul_left 6024 h) 6
  Nat.mul_le_mul (Nat.mul_le_mul_left 612 step) step

theorem dense (Q : List Nat) (b : Nat) :
    ∃ (t : Reduction.Target) (B : Nat),
      t.degree ≤ degreeCap (96 + 380*binaryLength Q) ∧
      0 < B ∧ B % 2 = b % 2 ∧ 2 * (B + Q.length) < t.degree ∧
      Shifted t (6 * 2^power Q) B (fun j => (Q[j]?).getD 0) := by
  obtain ⟨t,B,lim,pos,par,room,ok⟩ := prescribed_parity (binaryNet Q) (binaryMarks Q) b
  rw [(binary_size Q).2.2] at room
  have eq : counts (binaryNet Q) (binaryMarks Q) = fun j => (Q[j]?).getD 0 :=
    funext (binary_histogram Q)
  rw [eq] at ok
  exact ⟨t,B,Nat.le_trans lim (degreeCap_mono (dense_bounds Q).1),pos,par,room,ok⟩

/-- The factor 6·2^e is chosen before the parity, target or shift.
The quantified index j ranges over all naturals, including the tail. -/
theorem dense_realization (Q : List Nat) :
    ∃ e : Nat, e ≤ 161 + 632*binaryLength Q ∧
      ∀ b : Nat, ∃ (n : Nat) (hn : 0 < n) (c : Fin n → Fin n) (B : Nat),
        TreeTime.DefinitionAudit.Bij c ∧
        n ≤ degreeCap (96 + 380*binaryLength Q) ∧
        0 < B ∧ B % 2 = b % 2 ∧ 2 * (B + Q.length) < n ∧
        ∀ j, Size (Plain.Exact hn c j)
          (if j < B then 0 else (6 * 2^e) * (Q[j-B]?).getD 0) := by
  refine ⟨power Q,(dense_bounds Q).2,fun b => ?_⟩
  obtain ⟨t,B,lim,pos,par,room,ok⟩ := dense Q b
  refine ⟨_,t.positive,t.table.f,B,⟨t.table.inj,fun i => ⟨_,t.table.right i⟩⟩,
    lim,pos,par,room,fun j => ?_⟩
  rw [← ok.at_index]
  exact Plain.exact_size t j

#print axioms edges_eq
#print axioms dense_bounds
#print axioms dense
#print axioms dense_realization
end Count.Profile
