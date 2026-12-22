import BilinearProfiles
import DefinitionAudit

/-! Restate the histogram using ordinary bijective functions. The genus
condition is an equality of naturals, and divisibility refers directly to
the least positive return. Each function is counted once. -/
namespace Bilinear.Audit
open Count TreeTime.DefinitionAudit
variable {n : Nat}

def divisible (r : Fin n → Fin n) (x : Fin n) : Prop :=
  ∃ k, 0 < k ∧ iter r k x = x ∧
    (∀ j, 0 < j → iter r j x = x → k ≤ j) ∧ k % 3 = 0

noncomputable def countThirds (r : Fin n → Fin n) : Nat := by
  classical
  exact Completion.cycles r ((List.ofFn id).filter fun x => decide (divisible r x))

abbrev Plain (h : 0 < n) (c : Fin n → Fin n) (i j : Nat) :=
  {r : Fin n → Fin n // Bij r ∧
    (∀ x, c x = r (r (predMod h (r x)))) ∧
    2*i + Completion.cycles c (List.ofFn id) +
      Completion.cycles (fun x => r (r (r x))) (List.ofFn id) = n+1 ∧
    countThirds r = j}

theorem count_eq (r : Lift.Perm (Fin n)) :
    countThirds r.f = thirds (Lift.Cover.fin n) r := by
  classical
  have eq : (fun x => decide (divisible r.f x)) =
      (fun x => cycleLength (Lift.Cover.fin n) r x % 3 == 0) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,beq_iff_eq]
    obtain ⟨pos,ret,minimal⟩ := cycleLength_spec (Lift.Cover.fin n) r x
    constructor
    · rintro ⟨k,hk,hx,least,hd⟩
      rw [Nat.le_antisymm (minimal k hk hx) (least _ pos ret)]
      exact hd
    · exact fun hd => ⟨_,pos,ret,minimal,hd⟩
  unfold countThirds
  rw [eq]
  rfl

theorem plain_size (h : 0 < n) (C : Lift.Perm (Fin n)) (i j : Nat) :
    Size (Plain h C.f i j) (coefficient C i j) := by
  have pred : @Lift.physical n = predMod h := funext fun x => Fin.ext (Lift.physical_val x)
  let forget (x : Level C i j) : Plain h C.f i j :=
    ⟨x.val.val.f,⟨x.val.val.inj,fun y => ⟨_,x.val.val.right y⟩⟩,
      by rw [← pred]; exact x.val.property, by
        have hg := Profile.genus_exact h C x.val
        rw [(Prod.mk.inj x.property).1] at hg
        exact hg,
      (count_eq _).trans (Prod.mk.inj x.property).2⟩
  have finite : Size (Level C i j) (coefficient C i j) :=
    ((rows_size _).congr (printedIso ⟨n,h,C⟩)).part _
  apply finite.congr
  apply Iso.ofBijective forget
  constructor
  · intro x y he
    exact Subtype.ext (Subtype.ext (Lift.Perm.ext (congrFun (congrArg Subtype.val he))))
  · rintro ⟨r,hb,he,hg,ht⟩
    rw [← pred] at he
    let x : Lift.Solutions C.f Lift.physical := ⟨⟨r,fun y => Classical.choose (hb.2 y),
      fun y => hb.1 (Classical.choose_spec (hb.2 (r y))),
      fun y => Classical.choose_spec (hb.2 y)⟩,he⟩
    have d := Profile.genus_exact h C x
    change 2*i + Completion.cycles C.f (Lift.Cover.fin n).xs +
      Completion.cycles (Profile.cube x.val.f) (Lift.Cover.fin n).xs = _ at hg
    refine ⟨⟨x,Prod.ext ?_ ?_⟩,rfl⟩
    · change Profile.genus C x.val = i
      omega
    · exact (count_eq x.val).symm.trans ht

theorem plain (a b c d : Nat) :
    ∃ (n : Nat) (h : 0 < n) (C : Fin n → Fin n),
      n = 36*a+30*b+48*c+27*d+(if a+b+c+d = 0 then 30 else 0) ∧
      Bij C ∧ ∀ i j, Size (Plain h C i j) (value a b c d i j) := by
  obtain ⟨n,C,h,deg,eq⟩ := universal a b c d
  refine ⟨n,h,C.f,deg,⟨C.inj,fun y => ⟨_,C.right y⟩⟩,fun i j => ?_⟩
  rw [← eq i j]
  exact plain_size h C i j

#print axioms count_eq
#print axioms plain_size
#print axioms plain
end Bilinear.Audit
