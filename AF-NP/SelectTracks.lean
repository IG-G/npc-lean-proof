import SelectWire
import GraphReduction

/-!
Executable selection of the matching, wiring and two/three-point strings
of Sections 175-176. The enumeration fixes every tie. The proofs reuse
the two-orbit orientation lemma and the single pass of phase changes.
-/
namespace Completion
variable {α : Type}

variable [DecidableEq α]

-- Equal predicates select the same first entry, independently of how the
-- two membership tests were presented.
omit [DecidableEq α] in
private theorem first_eq (l : Lift.Cover α) {P Q : α → Prop}
    [d : DecidablePred P] [e : DecidablePred Q] (a : ∃ i, P i) (b : ∃ i, Q i)
    (eq : P = Q) : (select l P a).val = (select l Q b).val := by
  subst Q
  have same : d = e := Subsingleton.elim _ _
  subst e
  rfl

@[instance_reducible] private def tests (l : Lift.Cover α) (s t : α → α) (x : α) : DecidablePred (cell s t x) :=
  let a := orbit l (s ∘ t) x
  let b := orbit l (s ∘ t) (s x)
  fun y => decidable_of_iff (y ∈ a ∨ y ∈ b)
    (or_congr (orbit_iff _ _ _ _) (orbit_iff _ _ _ _))

private def repOf (l : Lift.Cover α) (s t : α → α) (x : α) :
    {z // cell s t x z} := by
  letI := tests l s t x
  exact select l _ ⟨x, .inl .refl⟩

private theorem repOf_eq (l : Lift.Cover α) (s t : α → α) {i j : α}
    (eq : cell s t i = cell s t j) :
    (repOf l s t i).val = (repOf l s t j).val := by
  unfold repOf
  exact first_eq l (d := tests l s t i) (e := tests l s t j) ⟨i,.inl .refl⟩ ⟨j,.inl .refl⟩ eq

private def matchingFor (l : Lift.Cover α) (path : α × Bool → α × Bool)
    (bij : Bijective path) : {take : α → Bool // Bijective (first path take)} := by
  let pairs := GraphSlots.cross l GraphSlots.bits
  obtain ⟨raw, lft, rgt⟩ := inverseOf pairs path bij
  let inv := tabulate pairs raw
  have left (i) : inv (path i) = i := by rw [show inv = raw from tabulate_eq pairs raw, lft]
  have right (i) : path (inv i) = i := by rw [show inv = raw from tabulate_eq pairs raw, rgt]
  let t (i : α × Bool) := inv (flip (path i))
  let rep (x) := (repOf pairs flip t x).val
  have h := orientation pairs.xs pairs.all flipPair (endPair left right) rep
    (fun x => (repOf pairs flip t x).property) (repOf_eq pairs flip t)
  let c (i : α × Bool) := Reach (flip ∘ t) i (rep i)
  letI : DecidablePred c := fun i =>
    decidable_of_iff (_ ∈ orbit pairs (flip ∘ t) i) (orbit_iff pairs _ i (rep i))
  obtain ⟨take, ht⟩ := chooseMatching l.xs l.all bij left c h.1 h.2
  exact ⟨tabulate l take, by rwa [tabulate_eq]⟩

private def finish (l : Lift.Cover α) {path : α × Bool → α × Bool}
    (bij : Bijective path) {wire : α → α} (hw : Bijective wire)
    {take : α → Bool} (ht : Bijective (first path take))
    (h : Full (first path take ∘ wire)) :
    {short : α → Bool // Full (run path wire short)} := by
  let pairs := GraphSlots.cross l GraphSlots.bits
  obtain ⟨raw, left, _⟩ := inverseOf l _ ht
  have inv (i) : tabulate l raw (first path take i) = i := by rw [tabulate_eq, left]
  obtain ⟨short, hs⟩ := joinWith l.xs l.all (reachDec pairs) bij hw inv h
  exact ⟨tabulate l short, by rwa [tabulate_eq]⟩

/-- Select the first matching by cover order, adjust its parity on the
spare pair, and join the remaining tracks in one pass over the ends. -/
def selectTracks (l : Lift.Cover α)
    (path : α × Bool → α × Bool) (bij : Bijective path) (p q : α) (hpq : p ≠ q)
    (h1 : path (p,false) = (q,false)) (h2 : path (q,false) = (p,false))
    (h3 : path (p,true) = (p,true)) (h4 : path (q,true) = (q,true)) :
    {a : (α → α) × (α → Bool) // Bijective a.1 ∧ Full a.1 ∧
      Full (fun t : α × Bool => path (a.1 t.1, a.2 t.1 ^^ t.2))} := by
  obtain ⟨take, ht⟩ := matchingFor l path bij
  obtain ⟨wire, hw, fw, either⟩ := wireFor l _ ht p q hpq
  letI := checkOrbit l _ (ht.comp hw) p
  if full : Full (first path take ∘ wire) then
    obtain ⟨short, hs⟩ := finish l bij hw ht full
    exact ⟨(wire, short), hw, fw, hs⟩
  else
    obtain ⟨other, eq⟩ := toggle hpq h1 h2 h3 h4 ht
    have good : Bijective (first path other) := by rw [eq]; exact ht.comp (swapBij _ _)
    have orbitAll : Full (first path other ∘ wire) := by rw [eq]; exact either.resolve_left full
    obtain ⟨short, hs⟩ := finish l bij hw good orbitAll
    exact ⟨(wire, short), hw, fw, hs⟩

#print axioms selectTracks

end Completion

namespace GraphSlots
open Completion
variable {E V : Type}

/-- Turn the choices back into uncontracted H and J tables for a given
rotation. Only the public incidence data and edge order enter this step. -/
def selectWiring (g : E → Bool → V) [DecidableEq E] (edges : Lift.Cover E)
    (ρ : Rotation g) : Wiring g := by
  let ps := portCover edges
  obtain ⟨⟨u,s⟩,bu,fu,fa⟩ := selectTracks ps (routes ρ) (routes_bijective ρ)
    (.spare false) (.spare true) (by simp) rfl rfl rfl rfl
  let l := siteCover edges s
  let w := startH ρ.prev ∘ u
  have bw : Bijective w := Bijective.comp (fromInverse (pathH_right ρ) (pathH_left ρ)) bu
  have e : pathH ρ.next ∘ w = u := funext fun _ => pathH_right ρ _
  obtain ⟨bh,bj⟩ := tables ρ bw s
  refine ⟨ρ,tabulate ps w,s,?_,?_,?_⟩
  · rwa [tabulate_eq]
  · rw [tabulate_eq]
    exact fullH l.xs l.all bh.1 (e.symm ▸ fu)
  · rw [tabulate_eq]
    exact projectAlt (fullAlt l.xs l.all bh.1 bj.1 fa)

#print axioms selectWiring
end GraphSlots
