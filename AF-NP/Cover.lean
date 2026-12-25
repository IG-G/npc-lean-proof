/-! An explicit enumeration of a finite type without repetition. -/
namespace Lift

variable {I : Type}

structure Cover (I : Type) where
  xs : List I
  nodup : xs.Nodup
  all : ∀ i, i ∈ xs

theorem Cover.ofFn {n : Nat} {f : Fin n → I} (inj : Function.Injective f) :
    (List.ofFn f).Nodup := by
  refine List.pairwise_iff_getElem.mpr ?_
  intro i j hi hj lt e
  rw [List.getElem_ofFn, List.getElem_ofFn] at e
  exact Nat.ne_of_lt lt (congrArg Fin.val (inj e))

def Cover.fin (m : Nat) : Cover (Fin m) where
  xs := List.ofFn id
  nodup := Cover.ofFn (fun _ _ h => h)
  all i := List.mem_ofFn.mpr ⟨i, rfl⟩

end Lift
