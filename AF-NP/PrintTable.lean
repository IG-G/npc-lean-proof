import Reduction
import Fibres
import FiniteSearch

/-!
Printing the explicit output table for a supplied wiring. The proof compares
the executable construction with Reduction.target, including its numbering.
-/
namespace Reduction
open Lift GraphSlots

variable {I V E : Type} {n : Nat} {g : E → Bool → V}

/-- A table lists images in order, starting at index zero. -/
def tableEntries (t : Target) : List Nat :=
  List.ofFn (fun i => (t.table.f i).val)

theorem tableEntries_length (t : Target) : (tableEntries t).length = t.degree :=
  List.length_ofFn

theorem tableEntries_get (t : Target) (i : Fin t.degree) :
    (tableEntries t)[i.val]'(by rw [tableEntries_length]; exact i.isLt) = (t.table.f i).val :=
  List.getElem_ofFn _

/-- Generate all inverse orbit prefixes with one scan. The extra endpoint
is the starting point again and has no separate label. -/
private def orbit (p : Perm I) (a : I) (n : Nat) : Array I :=
  ((List.replicate n ()).scanl (fun x _ => p.g x) a).dropLast.toArray

private theorem orbit_eq (l : Cover I) (p : Perm I) (a : I) :
    orbit p a l.xs.length = (List.ofFn (l.orbitPoint p a)).toArray := by
  have loop (k : Nat) :
      (List.replicate k ()).foldl (fun x _ => p.g x) a = Cover.walk p a k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ', List.foldl_append, ih]; rfl
  unfold orbit
  apply congrArg List.toArray
  apply List.ext_getElem (by simp)
  intro k hk hk'
  rw [List.getElem_dropLast, List.getElem_scanl, List.take_replicate,
      List.getElem_ofFn, Nat.min_eq_left (by simp at hk'; omega), loop]
  rfl

/-- Share the scan between point and rank lookups. -/
@[noinline] private def cachedNumber [DecidableEq I] (l : Cover I) (p : Perm I)
    (a : I) (full : Lift.Full p.f) :
    {b : Numbering p l.xs.length // b = l.number p a full} := by
  let data := orbit p a l.xs.length
  have hd : data = (List.ofFn (l.orbitPoint p a)).toArray := orbit_eq l p a
  let atLabel (i : Fin l.xs.length) :=
    data[i.val]'(by rw [hd, List.size_toArray, List.length_ofFn]; exact i.isLt)
  let getRank (x : I) : Fin l.xs.length :=
    ⟨data.idxOf x, by
      rw [hd, List.idxOf_toArray]
      exact (l.number p a full).rank x |>.isLt⟩
  have ha : atLabel = (l.number p a full).point := by
    funext i
    simp only [atLabel, hd, List.getElem_toArray, List.getElem_ofFn]
    rfl
  have hr : getRank = (l.number p a full).rank := by
    funext x
    apply Fin.ext
    simp only [getRank, hd, List.idxOf_toArray]
    rfl
  refine ⟨⟨atLabel, getRank, ?_, ?_, ?_⟩, ?_⟩
  · rw [ha, hr]; exact (l.number p a full).getRank
  · rw [ha, hr]; exact (l.number p a full).rankGet
  · rw [ha]; exact (l.number p a full).step
  · simp only [ha, hr]


private def plusOne (i : Fin n) : Fin n :=
  ⟨if i.val + 1 < n then i.val + 1 else 0, by split <;> omega⟩

private theorem plusPhysical (i : Fin n) : plusOne (physical i) = i := by
  apply Fin.ext
  simp only [plusOne, physical]
  split <;> split <;> omega

private theorem fixedGreen (s : Chart I) (x : Lift.Point s)
    (h : s.colour x = .G) : s.E x = x := by
  have e := s.E_backE x
  rwa [(s.fixD x).mp h] at e

section
variable {s : Chart I} (b : Numbering s.X n)

/-- White rows are fixed. On green rows X C = E fixes the row, so C
adds one modulo n. Only the three black rows per site require a search. -/
private def image (i : Fin n) : Fin n :=
  match s.colour (b.point i) with
  | .F => i
  | .G => plusOne i
  | .B => b.rank (s.C (b.point i))

private theorem image_eq : image b = (b.table s.target).f := by
  funext i
  unfold image
  cases h : s.colour (b.point i) with
  | B => rfl
  | F =>
    change i = b.rank (s.C (b.point i))
    rw [(s.fixC _).mp h, b.rankGet]
  | G =>
    have e := b.step ((b.table s.target).f i)
    rw [b.reads] at e
    change s.X.f (s.C (b.point i)) = _ at e
    rw [s.XC, fixedGreen s _ h] at e
    have d := congrArg b.rank e
    simp only [b.rankGet] at d
    exact (congrArg plusOne d).trans (plusPhysical _)

private def preimage (i : Fin n) : Fin n :=
  match s.colour (s.backC (b.point i)) with
  | .F => i
  | .G => physical i
  | .B => b.rank (s.backC (b.point i))

private theorem preimage_eq : preimage b = (b.table s.target).g := by
  funext i
  change preimage b i = b.rank (s.backC (b.point i))
  unfold preimage
  cases h : s.colour (s.backC (b.point i)) with
  | B => rfl
  | F =>
    have e := (s.fixC _).mp h
    rw [s.C_backC] at e
    rw [← e, b.rankGet]
  | G =>
    have e := b.step i
    change s.E (s.backC (b.point i)) = _ at e
    rw [fixedGreen s _ h] at e
    rw [e, b.rankGet]

@[noinline] private def cachedTable : Perm (Fin n) where
  f := image b
  g := preimage b
  left := by rw [image_eq, preimage_eq]; exact (b.table s.target).left
  right := by rw [image_eq, preimage_eq]; exact (b.table s.target).right

private theorem cachedTable_eq : cachedTable b = b.table s.target :=
  Perm.ext (congrFun (image_eq b))

end


/-- Compute and store the inverse table over the original site list.
Only the values of the public bijection are queried. -/
private def indexedPerm [DecidableEq I] (l : Cover I) (f : I → I)
    (bij : Completion.Bijective f) : Perm I := by
  let v := Completion.inverseOf l f bij
  refine ⟨f, Completion.tabulate l v.val, ?_, ?_⟩
  · rw [Completion.tabulate_eq]; exact v.property.1
  · rw [Completion.tabulate_eq]; exact v.property.2

private theorem indexedPerm_eq [DecidableEq I] (l : Cover I) (f : I → I)
    (bij : Completion.Bijective f) : indexedPerm l f bij = asPerm f bij :=
  Perm.ext (fun _ => rfl)

private def partRank {B : Type} [DecidableEq B] (l : Cover I) (parts : I → B) : I → Nat :=
  let keys := l.xs.map parts
  fun i => keys.idxOf (parts i)

private theorem partRank_eq {B : Type} [d : DecidableEq B] (l : Cover I)
    (parts : I → B) : partRank l parts = number l parts := by
  rw [Subsingleton.elim d (fun i j => Classical.propDecidable (i = j))]
  rfl

private def printChart [DecidableEq I] (s : Chart I) (l : Cover I) (a : I)
    (full : Lift.Full (fun i => s.H.f (s.J.f i))) : Target :=
  let labels := s.cover l
  let b := cachedNumber labels s.X (s.X.g (.A a)) (s.fullX full)
  ⟨labels.xs.length, List.length_pos_of_mem (labels.all (.A a)), cachedTable b.val⟩

private theorem printChart_eq [DecidableEq I] (s : Chart I) (l : Cover I) (a : I)
    (full : Lift.Full (fun i => s.H.f (s.J.f i))) :
    printChart s l a full =
      ⟨(s.cover l).xs.length, List.length_pos_of_mem ((s.cover l).all (.A a)),
       s.output l a full⟩ := by
  unfold printChart
  simp only [cachedTable_eq, (cachedNumber (s.cover l) s.X (s.X.g (.A a))
     (s.fullX full)).property]
  rfl

/-- This selection is entirely public. The wiring proof is used only
to justify the inverse lookups and to prove that the orbit is full. -/
def printTable [DecidableEq E] (l : Cover E) (u : Wiring g) : Target := by
  let xs := siteCover l u.short
  let pos : 0 < xs.xs.length := Nat.lt_trans (by decide) (degree_gt l u.short)
  let hp := indexedPerm xs _ (tables u.rotation u.bij u.short).1
  let jp := indexedPerm xs _ (tables u.rotation u.bij u.short).2
  let s := Lift.encode hp jp (partRank xs part) xs.xs.length pos
  exact printChart s xs (.spare false) u.full.2

theorem print_eq [d : DecidableEq E] (l : Cover E) (u : Wiring g) :
    printTable l u = target l u := by
  rw [Subsingleton.elim d (fun i j => Classical.propDecidable (i = j))]
  unfold printTable
  simp only [indexedPerm_eq, partRank_eq, printChart_eq]
  rfl

theorem print_correct [DecidableEq E] (l : Cover E) (u : Wiring g) :
    (printTable l u).degree ≤ limit l.xs.length ∧
    (Colourable g ↔ Reached (printTable l u).table) := by
  rw [print_eq]
  exact forEveryWiring l u

#print axioms tableEntries
#print axioms tableEntries_length
#print axioms tableEntries_get
#print axioms printTable
#print axioms print_eq
#print axioms print_correct

end Reduction
