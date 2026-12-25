import CountComplete
import DefinitionAudit

/-!
Check the statement using plain functions on Fin n. No inverse function,
table formatting or proof of bijectivity is counted as an extra choice.
Also bound the length of an answer in the binary convention of Metric.
-/
namespace Count.Audit
open TreeTime DefinitionAudit
variable {n : Nat}

def Solutions (h : 0 < n) (c : Fin n → Fin n) :=
  {r : Fin n → Fin n // Bij r ∧ ∀ i, c i = r (r (predMod h (r i)))}

private noncomputable def pack (c : Fin n → Fin n) (b : Bij c) : Lift.Perm (Fin n) :=
  ⟨c,fun i => Classical.choose (b.2 i),
    fun i => b.1 (Classical.choose_spec (b.2 (c i))),
    fun i => Classical.choose_spec (b.2 i)⟩

private noncomputable def forget (h : 0 < n) (c : Fin n → Fin n) :
    Iso (Lift.Solutions c Lift.physical) (Solutions h c) := by
  have eq : @Lift.physical n = predMod h := funext fun i => Fin.ext (Lift.physical_val i)
  rw [eq]
  exact ⟨fun r => ⟨r.val.f,⟨r.val.inj,fun y => ⟨r.val.g y,r.val.right y⟩⟩,r.property⟩,
    fun r => ⟨pack r.val r.property.1,r.property.2⟩,
    fun _ => Subtype.ext (Lift.Perm.ext (fun _ => rfl)),fun _ => rfl⟩

/-- All input words spelling this table have the same count. -/
theorem on_table (h : 0 < n) (c : Fin n → Fin n) (b : Bij c) (w : List Bool)
    (read : Binary.parse w = some (rows c)) :
    Size (Solutions h c) (multiplicity w) := by
  let t : Reduction.Target := ⟨n,h,pack c b⟩
  rw [multiplicity,read]
  exact (rows_size (rows c)).congr ((printedIso t).trans (forget h c))

/-- The extension outside the domain of nonempty permutation tables is zero. -/
theorem invalid (w : List Bool)
    (bad : ¬ ∃ (n : Nat) (c : Fin n → Fin n),
      0 < n ∧ Bij c ∧ Binary.parse w = some (rows c)) :
    multiplicity w = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨n,h,c,b,read,_⟩ := (language_iff w).mp ((positive_iff w).mp pos)
  exact bad ⟨n,c,h,b,read⟩

private theorem subset_bound {A : Type} {p : A → Prop} {a b : Nat}
    (l : Size {x // p x} a) (k : Size A b) : a ≤ b := by
  obtain ⟨u,rfl⟩ := l
  obtain ⟨v,rfl⟩ := k
  have nd : (u.xs.map Subtype.val).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (Subtype.ext eq)) u.nodup
  have le := nd.length_le_of_subset (l₂ := v.xs) (fun {_} _ => v.all _)
  rwa [List.length_map] at le

theorem output_length {f : FunctionOnWords} (h : SharpP f) :
    ∃ p : Poly, ∀ w, (bits (f w)).length ≤ p.val w.length := by
  obtain ⟨S,A,m,p,q,_,_,_,_,counts⟩ := h
  refine ⟨p + .lit 1,fun w => ?_⟩
  let b := p.val w.length
  have all := size_bits (Lift.Cover.fin b)
  rw [show (Lift.Cover.fin b).xs.length = b from List.length_ofFn] at all
  have le : f w ≤ 2^b := subset_bound (counts w) all
  change (bits (f w)).length ≤ b + 1
  apply bits_bound
  rw [Nat.pow_succ]
  have pos : 0 < 2^b := Nat.pow_pos (by decide)
  omega

-- Exhaust the functions on Fin 3 for the example below.
private def triple (x y z : Fin 3) : Fin 3 → Fin 3 :=
  fun i => if i = 0 then x else if i = 1 then y else z

private abbrev Three := Solutions (n := 3) (by decide) (triple 2 0 1)

private def a : Three := ⟨triple 0 1 2,by unfold Bij Function.Injective Function.Surjective; decide⟩
private def b : Three := ⟨triple 1 2 0,by unfold Bij Function.Injective Function.Surjective; decide⟩
private def c : Three := ⟨triple 2 0 1,by unfold Bij Function.Injective Function.Surjective; decide⟩

private theorem three : Size Three 3 := by
  have check : ∀ x y z : Fin 3, let r := triple x y z
      Function.Injective r → (∀ i, triple 2 0 1 i = r (r (predMod (by decide) (r i)))) →
      (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨
      (x = 2 ∧ y = 0 ∧ z = 1) := by
    unfold Function.Injective
    decide
  have diff (x y : Three) (h : x.val 0 ≠ y.val 0) : x ≠ y := fun e => h (e ▸ rfl)
  have ab := diff a b (by decide)
  have ac := diff a c (by decide)
  have bc := diff b c (by decide)
  refine ⟨⟨[a,b,c],by simp [ab,ac,bc],?_⟩,rfl⟩
  intro r
  have eq : r.val = triple (r.val 0) (r.val 1) (r.val 2) := by
    funext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with h | h | h <;> subst i <;> rfl
  have h := check (r.val 0) (r.val 1) (r.val 2)
  dsimp only at h
  rw [← eq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases h r.property.1.1 r.property.2 with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ <;>
    rw [x,y,z] at eq
  · exact Or.inl (Subtype.ext eq)
  · exact Or.inr (Or.inl (Subtype.ext eq))
  · exact Or.inr (Or.inr (Subtype.ext eq))

/-- A raw three-entry table spelling [2,0,1] has three solutions. -/
theorem example_three :
    multiplicity [true,true,true,false,false,false,true,true,false] = 3 := by
  have h := on_table (n := 3) (by decide) (triple 2 0 1)
    (by unfold Bij Function.Injective Function.Surjective; decide)
    [true,true,true,false,false,false,true,true,false] (by decide)
  exact h.eq.symm.trans three.eq

#print axioms example_three
#print axioms on_table
#print axioms invalid
#print axioms output_length
end Count.Audit
