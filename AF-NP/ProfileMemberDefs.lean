import ProfileMemberBits

/-! Total profile functions and languages on binary words. Malformed
inputs give zero for functions and rejection for languages. In a mean
comparison the denominator must be strictly positive. The comparison
itself is homogeneous, including on an empty fibre. -/
namespace Count.Profile
open TreeTime TapeBridge Reduction Evaluation Compare

namespace Member
def Code.idx := Code.table.prod Code.number

def Code.rat := Code.table.prod (Code.number.prod Code.positive)

def Code.accept {A : Type} (s : Code A) (q : A → Prop) (w : Bits) : Prop :=
  ∃ x, s.put x = w ∧ q x

theorem Code.accept_put {A : Type} (s : Code A) (q : A → Prop) (x : A) :
    s.accept q (s.put x) ↔ q x :=
  ⟨fun ⟨_,h,hq⟩ => s.inj h ▸ hq,fun h => ⟨x,rfl,h⟩⟩

noncomputable def tally (t : Target) (w : Nat → Nat) : Nat :=
  ((List.range (t.degree+1)).map fun j => coeff t j * w j).sum

def weight (a b n j : Nat) := a^j * b^(n-j)

noncomputable def evenSum (d b : Nat) (t : Target) :=
  tally t (fun j => if j%2 = 0 then weight d b t.degree j else 0)

noncomputable def oddSum (d b : Nat) (t : Target) :=
  tally t (fun j => if ¬ j%2 = 0 then weight d b t.degree j else 0)

theorem weighted_nat (t : Target) (a b : Nat) :
    (tally t (weight a b t.degree) : Int) = weighted (coeff t) t.degree a b := by
  unfold tally weighted
  generalize List.range (t.degree+1) = l
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,Int.natCast_add,ih,List.map_cons,List.sum_cons]
    simp only [weight,Int.natCast_mul,Int.natCast_pow,Int.mul_assoc]

theorem weighted_int (t : Target) (d b : Nat) :
    weighted (coeff t) t.degree (-(d : Int)) b = (evenSum d b t : Int) - oddSum d b t := by
  unfold evenSum oddSum tally weighted
  generalize List.range (t.degree+1) = l
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]
    rw [Int.neg_pow]
    by_cases h : j%2 = 0
    · simp [h,weight,Int.natCast_pow,Int.mul_assoc]
      omega
    · have h' : j%2 = 1 := by omega
      simp [h',weight,Int.natCast_pow,Int.mul_assoc,Int.neg_mul,Int.mul_neg]
      omega

end Member
open Member

def indexed (t : Target) (j : Nat) := frame (printed t) (bits j)
def ratio (t : Target) (a b : Nat) := frame (printed t) (frame (bits a) (bits b))

noncomputable def coefficient : FunctionOnWords :=
  Code.idx.total 0 fun x => coeff x.1 x.2

noncomputable def value (a b : Nat) : FunctionOnWords :=
  Code.table.total 0 fun t => tally t (weight a b t.degree)

noncomputable def signed (d b : Nat) : Bits → Int :=
  Code.table.total 0 fun t => weighted (coeff t) t.degree (-(d : Int)) b

def signTest (r : Relation) (d b : Nat) : Language :=
  Code.table.accept fun t => r (evenSum d b t) (oddSum d b t)

def meanTest (r : Relation) : Language :=
  Code.rat.accept fun x => r (x.2.2.val * moment (coeff x.1) x.1.degree)
    (x.2.1 * mass (coeff x.1) x.1.degree)

def genusTest (r : Relation) : Language :=
  Code.idx.accept fun x => ∃ j, r j x.2 ∧ 0 < coeff x.1 j

theorem coefficient_on (t : Target) (j : Nat) :
    coefficient (indexed t j) = coeff t j :=
  Code.idx.on_put _ (fun x => coeff x.1 x.2) (t,j)

theorem value_on (t : Target) (a b : Nat) :
    (value a b (printed t) : Int) = weighted (coeff t) t.degree a b := by
  have eq : value a b (printed t) = tally t (weight a b t.degree) :=
    Code.table.on_put _ (fun u => tally u (weight a b u.degree)) t
  rw [eq,weighted_nat]

theorem signed_on (t : Target) (d b : Nat) :
    signed d b (printed t) = weighted (coeff t) t.degree (-(d : Int)) b :=
  Code.table.on_put _ (fun u => weighted (coeff u) u.degree (-(d : Int)) b) t

theorem signTest_on (r : Relation) (t : Target) (d b : Nat) :
    signTest r d b (printed t) ↔ r (evenSum d b t) (oddSum d b t) :=
  Code.table.accept_put (fun u => r (evenSum d b u) (oddSum d b u)) t

theorem signTest_eq (t : Target) (d b : Nat) :
    signTest Eq d b (printed t) ↔ weighted (coeff t) t.degree (-(d : Int)) b = 0 := by
  rw [signTest_on,weighted_int]
  omega

theorem signTest_gt (t : Target) (d b : Nat) :
    signTest (· > ·) d b (printed t) ↔ 0 < weighted (coeff t) t.degree (-(d : Int)) b := by
  rw [signTest_on,weighted_int]
  omega

theorem meanTest_on (r : Relation) (t : Target) (a b : Nat) (hb : 0 < b) :
    meanTest r (ratio t a b) ↔ r (b * moment (coeff t) t.degree) (a * mass (coeff t) t.degree) :=
  Code.rat.accept_put (fun x => r (x.2.2.val * moment (coeff x.1) x.1.degree)
    (x.2.1 * mass (coeff x.1) x.1.degree)) (t,a,⟨b,hb⟩)

theorem genusTest_on (r : Relation) (t : Target) (i : Nat) :
    genusTest r (indexed t i) ↔ ∃ j, r j i ∧ 0 < coeff t j :=
  Code.idx.accept_put (fun x => ∃ j, r j x.2 ∧ 0 < coeff x.1 j) (t,i)

#print axioms coefficient_on
#print axioms value_on
#print axioms signed_on
#print axioms signTest_eq
#print axioms signTest_gt
#print axioms meanTest_on
#print axioms genusTest_on
end Count.Profile
