import BilinearStatistic

/-! Degree residues from the number of cycles whose lengths are
divisible by three, via an explicit partition into orbits. -/
namespace Bilinear
open Completion (Reach cycles)

variable {A : Type} (l : Lift.Cover A) (R : Lift.Perm A)

/-- A list recording the distinct points visited before the first
positive return to the initial point. -/
noncomputable def orbit (x : A) : List A :=
  List.ofFn fun i : Fin (cycleLength l R x) => iter R.f i.val x

theorem orbit_length (x : A) : (orbit l R x).length = cycleLength l R x :=
  List.length_ofFn

theorem orbit_nodup (x : A) : (orbit l R x).Nodup := by
  have inj (n : Nat) : Function.Injective (iter R.f n) := by
    induction n with
    | zero => exact fun {_ _} h => h
    | succ n ih => exact R.inj.comp ih
  apply List.pairwise_iff_getElem.mpr
  intro i j _ hj lt h
  rw [orbit_length] at hj
  simp only [orbit,List.getElem_ofFn] at h
  have equal : iter R.f (j-i) x = x := by
    apply inj i
    rw [← iter_add,show j-i+i = j by omega]
    exact h.symm
  have := (cycleLength_spec l R x).2.2 _ (by omega) equal
  omega

theorem orbit_mem (x y : A) : y ∈ orbit l R x ↔ Reach R.f x y := by
  rw [orbit,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    have walk (j : Nat) : Reach R.f x (iter R.f j x) := by
      induction j with
      | zero => exact .refl
      | succ _ ih => exact ih.step
    exact walk i.val
  · intro h
    obtain ⟨pos,ret,_⟩ := cycleLength_spec l R x
    induction h with
    | refl => exact ⟨⟨0,pos⟩,rfl⟩
    | step _ ih =>
      obtain ⟨i,rfl⟩ := ih
      by_cases last : i.val+1 < cycleLength l R x
      · exact ⟨⟨i.val+1,last⟩,rfl⟩
      rw [show cycleLength l R x = i.val+1 by omega] at ret
      exact ⟨⟨0,pos⟩,ret.symm⟩

theorem length_invariant {x y : A} (h : Reach R.f x y) :
    cycleLength l R x = cycleLength l R y := by
  rw [← orbit_length,← orbit_length]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (orbit_nodup l R _) (orbit_nodup l R _)).mpr
  intro z
  rw [orbit_mem,orbit_mem]
  exact ⟨fun hz => (h.symm l.xs l.all R.inj).trans hz,fun hz => h.trans hz⟩

namespace Partition

private noncomputable def good (x : A) := cycleLength l R x % 3 == 0

private theorem hit_good {x : A} (hx : good l R x = true) (xs : List A) :
    Completion.Hits R.f x (xs.filter (good l R)) ↔ Completion.Hits R.f x xs := by
  constructor
  · rintro ⟨y,hy,r⟩
    exact ⟨y,(List.mem_filter.mp hy).1,r⟩
  · rintro ⟨y,hy,r⟩
    have gy : good l R y = true := by
      unfold good at *
      rwa [← length_invariant l R r]
    exact ⟨y,List.mem_filter.mpr ⟨hy,gy⟩,r⟩

private theorem collect (xs : List A) :
    ∃ ys, (∀ y ∈ ys, y ∈ xs) ∧ (∀ x ∈ xs, Completion.Hits R.f x ys) ∧
      (ys.flatMap (orbit l R)).Nodup ∧ ys.length = cycles R.f xs ∧
      (ys.filter (good l R)).length = cycles R.f (xs.filter (good l R)) := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp,by simp,List.Pairwise.nil,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,sub,hit,nd,len,div⟩ := ih
    rw [cycles,List.filter_cons]
    split
    · rename_i h
      refine ⟨ys,fun y hy => List.mem_cons_of_mem _ (sub y hy),?_,nd,len,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · obtain ⟨b,hb,r⟩ := h
          obtain ⟨c,hc,s⟩ := hit b hb
          exact ⟨c,hc,r.trans s⟩
        exact hit a ha
      · split
        · rename_i gx
          rw [cycles,ite_eq_left ((hit_good l R gx xs).mpr h)]
          exact div
        exact div
    · rename_i h
      refine ⟨x::ys,?_,?_,?_,by rw [List.length_cons,len],?_⟩
      · intro y hy
        exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (sub y))
      · intro a ha
        rw [Completion.hits_cons]
        rcases List.mem_cons.mp ha with rfl | ha
        · exact .inl .refl
        exact .inr (hit a ha)
      · rw [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨orbit_nodup l R x,nd,?_⟩
        rintro a ha _ hb rfl
        obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp hb
        exact h ⟨y,sub y hy,((orbit_mem l R _ _).mp ha).trans
          (((orbit_mem l R _ _).mp mem).symm l.xs l.all R.inj)⟩
      · rw [List.filter_cons]
        split
        · rename_i gx
          rw [cycles,ite_eq_right (h ∘ (hit_good l R gx xs).mp),List.length_cons,div]
        exact div

private theorem residue (xs : List Nat) :
    let k := (xs.filter (fun n => n % 3 == 0)).length
    (k = xs.length → xs.sum % 3 = 0) ∧ (k + 1 = xs.length → xs.sum % 3 ≠ 0) := by
  dsimp only
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have bound := List.length_filter_le (fun n : Nat => n % 3 == 0) xs
    rw [List.sum_cons,List.filter_cons,List.length_cons,Nat.add_mod]
    simp only [beq_iff_eq]
    split
    · rename_i h
      rw [List.length_cons,h,Nat.zero_add,Nat.mod_mod]
      constructor
      · intro len
        exact ih.1 (by omega)
      · intro len
        exact ih.2 (by omega)
    · rename_i h
      constructor
      · intro len
        omega
      · intro len
        rw [ih.1 (by omega),Nat.add_zero,Nat.mod_mod]
        exact h

end Partition

/-- Choose one representative per cycle. The orbits at these
representatives partition the labels, and filtering the representatives
by the divisibility test gives exactly the statistic in the profile. -/
theorem orbit_partition :
    ∃ ys : List A, (ys.flatMap (orbit l R)).Perm l.xs ∧
      ys.length = cycles R.f l.xs ∧
      (ys.filter fun x => cycleLength l R x % 3 == 0).length = thirds l R := by
  obtain ⟨ys,_,hit,nd,len,div⟩ := Partition.collect l R l.xs
  refine ⟨ys,?_,len,div⟩
  apply (List.perm_ext_iff_of_nodup nd l.nodup).mpr
  intro x
  refine ⟨fun _ => l.all x,fun hx => ?_⟩
  obtain ⟨y,hy,r⟩ := hit x hx
  exact List.mem_flatMap.mpr ⟨y,hy,(orbit_mem l R _ _).mpr (r.symm l.xs l.all R.inj)⟩

theorem cycle_lengths :
    ∃ xs : List Nat, xs.sum = l.xs.length ∧ xs.length = cycles R.f l.xs ∧
      (xs.filter fun n => n % 3 == 0).length = thirds l R := by
  obtain ⟨ys,part,len,div⟩ := orbit_partition l R
  refine ⟨ys.map (cycleLength l R),?_,by rw [List.length_map,len],?_⟩
  · have eq := part.length_eq
    simpa only [List.length_flatMap,orbit_length] using eq
  · rw [List.filter_map,List.length_map]
    exact div

theorem thirds_le : thirds l R ≤ cycles R.f l.xs := by
  obtain ⟨ys,_,len,div⟩ := orbit_partition l R
  rw [← len,← div]
  exact List.length_filter_le _ _

theorem all_divisible (h : thirds l R = cycles R.f l.xs) : l.xs.length % 3 = 0 := by
  obtain ⟨xs,total,len,div⟩ := cycle_lengths l R
  rw [← total]
  exact (Partition.residue xs).1 (div.trans (h.trans len.symm))

theorem one_exception (h : thirds l R + 1 = cycles R.f l.xs) : l.xs.length % 3 ≠ 0 := by
  obtain ⟨xs,total,len,div⟩ := cycle_lengths l R
  rw [← total]
  exact (Partition.residue xs).2 (by rw [div,h,len])

#print axioms orbit_partition
#print axioms cycle_lengths
#print axioms thirds_le
#print axioms all_divisible
#print axioms one_exception

end Bilinear
