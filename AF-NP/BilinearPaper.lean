import BilinearAddition
import BilinearAudit
import BilinearFive

/-! A statement check using the greatest label in each cycle. Neither
the recursive cycle counter nor the score function occurs in the
specification of the coefficient. -/
namespace Bilinear.Paper
open Count TreeTime.DefinitionAudit
variable {n : Nat}

def greatest (f : Fin n → Fin n) (x : Fin n) : Prop :=
  ∀ j, (iter f j x).val ≤ x.val

noncomputable def representatives (f : Fin n → Fin n) : List (Fin n) := by
  classical
  exact (List.ofFn id).filter fun x => decide (greatest f x)

noncomputable def t3 (r : Fin n → Fin n) : Nat := by
  classical
  exact ((representatives r).filter fun x => decide (Audit.divisible r x)).length

abbrev Solutions (h : 0 < n) (C : Fin n → Fin n) (i j : Nat) :=
  {r : Fin n → Fin n // Bij r ∧
    (∀ x, C x = r (r (predMod h (r x)))) ∧
    2*i + (representatives C).length +
      (representatives (fun x => r (r (r x)))).length = n+1 ∧ t3 r = j}

private theorem reach (f : Fin n → Fin n) (x : Fin n) (j : Nat) :
    Completion.Reach f x (iter f j x) := by
  induction j with
  | zero => exact .refl
  | succ _ ih => exact ih.step

private theorem walk {f : Fin n → Fin n} {x y : Fin n}
    (h : Completion.Reach f x y) : ∃ k, iter f k x = y := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨k,rfl⟩ := ih
    exact ⟨k+1,rfl⟩

private theorem ordered (n : Nat) :
    (List.ofFn (id : Fin n → Fin n)).Pairwise (fun i j => i.val < j.val) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j _ _ h
  simp only [List.getElem_ofFn,id_eq]
  exact h

open scoped Classical in
private theorem count (f : Fin n → Fin n) (xs : List (Fin n))
    (inc : xs.Pairwise fun i j => i.val < j.val)
    (tail : ∀ x ∈ xs, ∀ k, x.val < (iter f k x).val → iter f k x ∈ xs) :
    Completion.cycles f xs = (xs.filter fun x => decide (greatest f x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨less,inc'⟩ := List.pairwise_cons.mp inc
    have inTail (y : Fin n) (hy : y ∈ x::xs) (k : Nat)
        (lt : y.val < (iter f k y).val) : iter f k y ∈ xs := by
      have le : x.val ≤ y.val := by
        rcases List.mem_cons.mp hy with rfl | mem
        · exact Nat.le_refl _
        exact Nat.le_of_lt (less _ mem)
      exact (List.mem_cons.mp (tail y hy k lt)).resolve_left
        (fun eq => by rw [eq] at lt; omega)
    have sub := ih inc' (fun y hy => inTail y (List.mem_cons_of_mem _ hy))
    have iff : greatest f x ↔ ¬ Completion.Hits f x xs := by
      constructor
      · rintro g ⟨y,mem,h⟩
        obtain ⟨k,rfl⟩ := walk h
        exact Nat.not_lt_of_le (g k) (less _ mem)
      · intro no k
        exact Nat.le_of_not_gt fun lt =>
          no ⟨_,inTail x (by simp) k lt,reach f x k⟩
    rw [Completion.cycles,List.filter_cons,sub]
    by_cases h : Completion.Hits f x xs <;> simp [iff,h]

theorem cycles_eq (f : Fin n → Fin n) :
    Completion.cycles f (List.ofFn id) = (representatives f).length :=
  count f _ (ordered n) fun _ _ _ _ => List.mem_ofFn.mpr ⟨_,rfl⟩

private theorem advances (r : Fin n → Fin n) (b : Bij r) (x : Fin n)
    (k : Nat) (hx : Audit.divisible r x) : Audit.divisible r (iter r k x) := by
  have inj : Function.Injective (iter r k) := by
    induction k with
    | zero => exact fun {_ _} h => h
    | succ _ ih => exact b.1.comp ih
  have returns (t : Nat) : iter r t (iter r k x) = iter r k x ↔ iter r t x = x := by
    rw [← iter_add,Nat.add_comm,iter_add]
    exact ⟨fun h => inj h,congrArg _⟩
  obtain ⟨m,pos,ret,minimal,res⟩ := hx
  exact ⟨m,pos,(returns m).mpr ret,fun j p e => minimal j p ((returns j).mp e),res⟩

theorem thirds_eq (r : Fin n → Fin n) (b : Bij r) : Audit.countThirds r = t3 r := by
  classical
  let ok (x : Fin n) := decide (Audit.divisible r x)
  have tail : ∀ x ∈ (List.ofFn id).filter ok, ∀ k, x.val < (iter r k x).val →
      iter r k x ∈ (List.ofFn id).filter ok := by
    intro x hx k _
    exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨_,rfl⟩,decide_eq_true
      (advances r b x k (of_decide_eq_true (List.mem_filter.mp hx).2))⟩
  unfold Audit.countThirds t3 representatives
  rw [count r _ ((ordered n).filter ok) tail,List.filter_filter,List.filter_filter]
  simp only [ok,Bool.and_comm]

/-- The coefficient is the size of the specified set for every target. -/
theorem size (h : 0 < n) (C : Lift.Perm (Fin n)) (i j : Nat) :
    Size (Solutions h C.f i j) (coefficient C i j) := by
  apply (Audit.plain_size h C i j).congr
  refine ⟨fun x => ⟨x.val,x.property.1,x.property.2.1,?_,?_⟩,
    fun x => ⟨x.val,x.property.1,x.property.2.1,?_,?_⟩,fun _ => rfl,fun _ => rfl⟩
  · rw [← cycles_eq,← cycles_eq]
    exact x.property.2.2.1
  · rw [← thirds_eq _ x.property.1]
    exact x.property.2.2.2
  · rw [cycles_eq,cycles_eq]
    exact x.property.2.2.1
  · rw [thirds_eq _ x.property.1]
    exact x.property.2.2.2

def expected (a b c d : Nat) : Nat → Nat → Nat
  | 0, 0 => a
  | 1, 0 => b
  | 0, 1 => c
  | 1, 1 => d
  | _, _ => 0

private theorem positions (a b c d i j : Nat) :
    value a b c d i j = expected a b c d i j := by
  rcases i with _|_|i <;> rcases j with _|_|j <;> simp [value,expected]

/-- The distances in the paper run in predecessor order. -/
def distances (a b c d k : Nat) : Fin 8 → Nat
  | 0 => 3*a+2*b+4*c+2*d+2*k
  | 1 => a+2*b+2*c+d+k
  | 2 => 9*a+8*b+12*c+7*d+8*k
  | 3 => 4*a+2*b+4*c+2*d+3*k
  | 4 => 6*a+5*b+8*c+5*d+5*k
  | 5 => 5*a+4*b+6*c+4*d+4*k
  | 6 => 6*a+5*b+8*c+4*d+5*k
  | _ => 2*a+2*b+4*c+2*d+2*k

private theorem rows (a b c d k : Nat) :
    distances a b c d k = gaps a b c d k := by
  funext i
  revert i
  apply eight
  all_goals simp only [gaps,va,vb,vc,vd,vk,vec,distances] <;> omega

/-- Section 15, with nonnegative padding. The target has exactly the four
specified transpositions. The same target works at all exponent pairs. -/
theorem section15 (a b c d k : Nat) (pos : 0 < a+b+c+d+k) :
    ∃ (n : Nat) (h : 0 < n) (C : Fin n → Fin n) (m : Fin 8 → Fin n),
      n = 36*a+30*b+48*c+27*d+30*k ∧ Bij C ∧
      Function.Injective m ∧ (m 0).val = 0 ∧
      (∀ i, m (i+1) = iter (predMod h) (distances a b c d k i) (m i)) ∧
      (∀ i, C (m i) = m (if i.val % 2 = 0 then i+1 else i-1)) ∧
      (∀ x, (∀ i, x ≠ m i) → C x = x) ∧
      ∀ i j, Size (Solutions h C i j) (expected a b c d i j) := by
  obtain ⟨n,C,m,deg,h,root,tar,ar,eq⟩ := construction a b c d k pos
  refine ⟨n,h,C.f,m,deg,⟨C.inj,fun x => ⟨_,C.right x⟩⟩,tar.inj,root,?_,?_,tar.fix,?_⟩
  · have phys : predMod h = @Lift.physical n := funext fun x => Fin.ext (Lift.physical_val x).symm
    rw [phys,rows]
    exact fun i => (ar.stop i).symm
  · have pairs : ∀ i : Fin 8, mate i = (if i.val % 2 = 0 then i+1 else i-1) := by decide
    exact fun i => (tar.swap i).trans (congrArg m (pairs i))
  · intro i j
    rw [← positions,← eq]
    exact size h C i j

private theorem degree {e : Vec} {C : Lift.Perm (Fin n)} (h : Placed C e) :
    n = (List.ofFn e).sum := by
  obtain ⟨X,m,tar,_,ar,cov,_⟩ := h
  exact (size_fin n).eq.symm.trans (ar.size X.inj tar.inj cov).eq

/-- Addition works for any placements with the specified gaps, including
a sum of two already padded inputs. -/
theorem sum {p q a b c d k u v w y l : Nat}
    {C : Lift.Perm (Fin n)} {D : Lift.Perm (Fin p)} {E : Lift.Perm (Fin q)}
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (hc : Placed C (distances a b c d k))
    (hd : Placed D (distances u v w y l))
    (he : Placed E (fun i => distances a b c d k i + distances u v w y l i)) :
    q = n+p ∧ ∀ i j, card (Solutions hq E.f i j) =
      card (Solutions hn C.f i j) + card (Solutions hp D.f i j) := by
  rw [rows] at hc hd
  rw [rows,rows,gaps_add] at he
  constructor
  · have x := degree hc
    have y' := degree hd
    have z := degree he
    rw [gaps_sum] at x y' z
    omega
  · intro i j
    rw [(size hq E i j).eq,(size hn C i j).eq,(size hp D i j).eq,
      he.exact,hc.exact,hd.exact,values_add]

/-- Section 120 in terms of actual solutions, for any target of defect
five with at least one solution of weight zu. -/
theorem section120 (h : 0 < n) (C : Fin n → Fin n) (b : Bij C)
    (defect : (representatives C).length + 5 = n)
    (mix : Nonempty (Solutions h C 1 1)) :
    n % 3 ≠ 0 ∧ ∀ i j, Nonempty (Solutions h C i j) → i+j ≤ 2 ∧ j ≤ 1 := by
  let p : Lift.Perm (Fin n) :=
    ⟨C,fun x => Classical.choose (b.2 x),
      fun x => b.1 (Classical.choose_spec (b.2 (C x))),
      fun x => Classical.choose_spec (b.2 x)⟩
  have hit (i j : Nat) (s : Nonempty (Solutions h C i j)) : 0 < coefficient p i j := by
    obtain ⟨x⟩ := s
    obtain ⟨l,len⟩ := size h p i j
    rw [← len]
    exact List.length_pos_of_mem (l.all x)
  rw [← cycles_eq] at defect
  obtain ⟨res,only⟩ := support_five h (C := p) defect (hit _ _ mix)
  exact ⟨res,fun i j x => only i j (hit i j x)⟩

#print axioms cycles_eq
#print axioms thirds_eq
#print axioms size
#print axioms section15
#print axioms sum
#print axioms section120

end Bilinear.Paper
