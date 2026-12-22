import ProfileRouting

/-!
Move phase contributions to the arrival port. The delay of each public
exit is fixed even when the path action changes a distinguished position.
The counting statement is conditional on the specified route state count.
-/
namespace Count.Profile
open Lift

variable {P : Type}

def Route.rephase (r : Route P) (f : P → P) (b : P → Fin 3) : Route P :=
  ⟨r.link, fun i => r.res i + b (r.link.f (f i)) - b i⟩

/-- Adding a difference of endpoint weights preserves the entire state space. -/
def Route.rephaseIso (r : Route P) (f : P → P) (b : P → Fin 3) :
    Iso (r.States f) ((r.rephase f b).States f) where
  toFun x := ⟨fun i j => x.val i (j + b i), by
    intro i j
    simp only [rephase]
    rw [x.property]
    exact congrArg (x.val i) ((show ∀ j u v w : Fin 3,
      j + v + u = j + (u + v - w) + w by decide) _ _ _ _)⟩
  invFun x := ⟨fun i j => x.val i (j - b i), by
    intro i j
    have e := x.property i (j - b (r.link.f (f i)))
    simp only [rephase] at e
    dsimp only
    rw [e]
    exact congrArg (x.val i) ((show ∀ j u v w : Fin 3,
      j - v + (u + v - w) = j + u - w by decide) _ _ _ _)⟩
  left x := by
    apply Subtype.ext
    funext i j
    exact congrArg (x.val i) ((show ∀ j v : Fin 3, j - v + v = j by decide) _ _)
  right x := by
    apply Subtype.ext
    funext i j
    exact congrArg (x.val i) ((show ∀ j v : Fin 3, j + v - v = j by decide) _ _)

namespace Routing

def arrivalDelay (r : Route P) (u : Perm P) (h : P → Nat) (d : P) : Fin 3 :=
  let p := r.link.f (u.f d)
  r.res p - Fin.ofNat 3 (h p)

variable {C L : Type} {c : Core C P L}

theorem arrival_exists (ok : Good c) (m : Cover C) (l : Cover P)
    (r : Route P) (u : Perm P) (h : P → Nat) :
    Nonempty (Wiring c (r.link.comp u) (arrivalDelay r u h)) :=
  realize ok m l _ _

/-- No invariance of the entrance residue or the path length is assumed. -/
theorem Wiring.arrival_cost {r : Route P} {u : Perm P} {h : P → Nat}
    {extra : Nat} (w : Wiring c (r.link.comp u) (arrivalDelay r u h) extra)
    (m : Cover C) (l : Cover P) (i : C)
    (x : Solutions c) (track normalized : P → P)
    (paths : ∀ p, Steps (c.xH x.val) (x.val.f (c.headH p)) (track p) (h p))
    (out : ∀ j, ∃ p, Walk (c.xH x.val) j p)
    (rename : ∀ p, u.f (track p) = normalized p)
    {t : Nat} (cost : Cost (r.States normalized) t) :
    Cost (Inv (cube (((w.iso m l i).toFun x).val.f ∘ (w.partition m l i).H.f))) t := by
  let b := fun p => r.res p - Fin.ofNat 3 (h p)
  apply w.phase_cost m l i x (r.rephase normalized b).res track h paths out
  · intro p
    simp only [arrivalDelay, Route.rephase, b, rename]
    exact (show ∀ a d y : Fin 3, a + y = d + y - (d - a) by decide) _ _ _
  · have eq : normalized = u.f ∘ track := funext (fun p => (rename p).symm)
    rw [eq] at cost ⊢
    exact cost.congr (r.rephaseIso _ b)

#print axioms Count.Profile.Route.rephaseIso
#print axioms arrival_exists
#print axioms Wiring.arrival_cost
end Routing
end Count.Profile
