import ProfileConsequences
import ProfileSelector

/-! Apply the selector directly to two networks. In particular these
statements do not require a circuit for counting network assignments.
They establish the identities on the physical tables. -/
namespace Count.Profile
open TreeTime Evaluation

theorem signed_networks (a c : Net) {f g : Nat} (hf : Size (Labellings a) f) (hg : Size (Labellings c) g)
    (d b : Nat) (hd : 0 < d) (hb : 0 < b) :
    ∃ (t : Reduction.Target) (A B : Nat), 0 < A ∧ 0 < B ∧ B % 2 = 0 ∧
      Two (coeff t) t.degree B A (d*(f+1)) (b*(g+1)) ∧
      0 < coeff t B ∧ 0 < coeff t (B+1) ∧
      weighted (coeff t) t.degree (-(d : Int)) b /
        (factor t.degree B A (-(d : Int)) b * d) = (f : Int) - g ∧
      (weighted (coeff t) t.degree (-(d : Int)) b = 0 ↔ f = g) ∧
      (0 < weighted (coeff t) t.degree (-(d : Int)) b ↔ g < f) := by
  obtain ⟨z,i,h⟩ := selector_weighted_plus_one a c d b
  rw [Size.eq hf,Size.eq hg] at h
  obtain ⟨t,B,_,pos,even,pair⟩ := two_scores z [i] _ _ h
  have p := multiplier_pos z [i]
  exact ⟨t,_,B,p,pos,even,pair,pair.nonempty_negative hd hb p even⟩

theorem mean_networks (a c : Net) {f g : Nat} (hf : Size (Labellings a) f) (hg : Size (Labellings c) g) :
    ∃ (t : Reduction.Target) (A B : Nat), 0 < A ∧
      Two (coeff t) t.degree B A (g+1) (f+1) ∧
      0 < mass (coeff t) t.degree ∧
      (2 * moment (coeff t) t.degree = (2*B+1) * mass (coeff t) t.degree ↔ f = g) ∧
      ((2*B+1) * mass (coeff t) t.degree < 2 * moment (coeff t) t.degree ↔ g < f) := by
  obtain ⟨z,i,h⟩ := selector_plus_one c a
  rw [Size.eq hf,Size.eq hg] at h
  obtain ⟨t,B,_,_,_,pair⟩ := two_scores z [i] _ _ h
  have p := multiplier_pos z [i]
  exact ⟨t,_,B,p,pair,pair.nonempty_mean p⟩

theorem extrema_network (a : Net) {f : Nat} (hf : Size (Labellings a) f) :
    (∃ (t : Reduction.Target) (B : Nat),
      0 < coeff t B ∧ (0 < coeff t (B+1) ↔ 0 < f) ∧
      ((∃ j, B+1 ≤ j ∧ 0 < coeff t j) ↔ 0 < f)) ∧
    (∃ (t : Reduction.Target) (B : Nat),
      0 < coeff t (B+1) ∧ ((∃ j, j ≤ B ∧ 0 < coeff t j) ↔ 0 < f)) := by
  constructor
  · obtain ⟨z,i,h⟩ := selector Selector.unit a
    rw [Selector.unit_card,hf.eq] at h
    obtain ⟨t,B,_,_,_,pair⟩ := two_scores z [i] _ _ h
    have p := multiplier_pos z [i]
    have e := pair.extrema p
    exact ⟨t,B,by rw [pair.first,Nat.mul_one]; exact p,e.1,e.2.1⟩
  · obtain ⟨z,i,h⟩ := selector a Selector.unit
    rw [Selector.unit_card,hf.eq] at h
    obtain ⟨t,B,_,_,_,pair⟩ := two_scores z [i] _ _ h
    have p := multiplier_pos z [i]
    exact ⟨t,B,by rw [pair.second,Nat.mul_one]; exact p,(pair.extrema p).2.2⟩

#print axioms signed_networks
#print axioms mean_networks
#print axioms extrema_network
end Count.Profile
