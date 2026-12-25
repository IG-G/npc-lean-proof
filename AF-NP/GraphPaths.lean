import GraphSlots
import CompletionTracks

/-!
Sections 174-176. The partial paths and the two phase choices of the strings.
The path maps here are explicit functions of the occurrence rotation alone.
-/
namespace GraphSlots
open FourPositions Point Slot Completion
variable {E V : Type} {g : E → Bool → V} {s : Port E → Bool}
  {n : Occ E → Occ E} {w : Port E → Port E}

/-- End of the H-path beginning at headH p. -/
def pathH (n : Occ E → Occ E) : Port E → Port E
  | .prod d false i => .dup (n (d,true),false) false i
  | .prod d true i => .prod d false i
  | .dup (o,false) false i => .dup (o,true) false i
  | .dup ((d,false),true) false i => .prod d true i
  | .dup ((d,true),true) false i => .dup (n (d,false),false) false i
  | .dup k true i => .dup k true i
  | .spare u => .spare u

/-- Start of an H-path indexed by its end, using the inverse rotation. -/
def startH (r : Occ E → Occ E) : Port E → Port E
  | .prod d false i => .prod d true i
  | .prod d true i => .dup ((d,false),true) false i
  | .dup (o,false) false i =>
    if (r o).2 then .prod (r o).1 false i else .dup (((r o).1,true),true) false i
  | .dup (o,true) false i => .dup (o,false) false i
  | .dup k true i => .dup k true i
  | .spare u => .spare u

theorem pathH_left (ρ : Rotation g) (p : Port E) :
    startH ρ.prev (pathH ρ.next p) = p := by
  cases p with
  | prod d j i => cases j <;> simp [pathH, startH, ρ.left]
  | dup k j i =>
    obtain ⟨⟨d,u⟩,v⟩ := k
    cases j <;> cases u <;> cases v <;> simp [pathH, startH, ρ.left]
  | spare u => rfl

theorem pathH_right (ρ : Rotation g) (p : Port E) :
    pathH ρ.next (startH ρ.prev p) = p := by
  cases p with
  | prod d j i => cases j <;> rfl
  | dup k j i =>
    obtain ⟨o,u⟩ := k
    cases j <;> cases u <;> try (simp [pathH, startH]; done)
    have e := ρ.right o
    cases h : ρ.prev o with
    | mk d j =>
      rw [h] at e
      cases j <;> simp [pathH, startH, h, e]
  | spare u => rfl

/-- False means J is due, true means H is due. -/
def alt (n : Occ E → Occ E) (w : Port E → Port E) : Site s × Bool → Site s × Bool
  | (x,false) => (J n w x,true)
  | (x,true) => (H n w x,false)

def headAlt : Port E × Bool → Site s × Bool
  | (p,false) => (headH p,false)
  | (p,true) => (headJ p,true)

def tailAlt : Port E × Bool → Site s × Bool
  | (p,false) => (tailJ p,false)
  | (p,true) => (tailH p,true)

/-- From the two starts at each free entrance to the two ends per exit. -/
def pathAlt (n : Occ E → Occ E) : Port E × Bool → Port E × Bool
  | (.prod d false i,false) => (.prod d true i,false)
  | (.prod d false i,true) => (.prod d false i,true)
  | (.prod d true i,false) => (.dup (n (d,true),true) true (back i),true)
  | (.prod d true i,true) => (.dup (n (d,false),false) true i,true)
  | (.dup k false i,false) => (.dup k true i,false)
  | (.dup k false i,true) => (.dup k false i,true)
  | (.dup ((d,false),false) true i,false) => (.dup (n (d,false),true) true i,true)
  | (.dup ((d,true),false) true i,false) => (.prod d true i,true)
  | (.dup ((d,false),true) true i,false) => (.prod d false i,false)
  | (.dup ((d,true),true) true i,false) => (.dup (n (d,true),false) true i,true)
  | (.dup k true i,true) => (.dup k false i,false)
  | (.spare u,false) => (.spare (!u),false)
  | (.spare u,true) => (.spare u,true)

def startAlt (r : Occ E → Occ E) : Port E × Bool → Port E × Bool
  | (.prod d false i,false) => (.dup ((d,false),true) true i,false)
  | (.prod d false i,true) => (.prod d false i,true)
  | (.prod d true i,false) => (.prod d false i,false)
  | (.prod d true i,true) => (.dup ((d,true),false) true i,false)
  | (.dup k false i,false) => (.dup k true i,true)
  | (.dup k false i,true) => (.dup k false i,true)
  | (.dup k true i,false) => (.dup k false i,false)
  | (.dup (o,j) true i,true) =>
    if (r o).2 = j then (.prod (r o).1 true (if j then z i else i), !j)
    else (.dup (r o,(r o).2) true i,false)
  | (.spare u,false) => (.spare (!u),false)
  | (.spare u,true) => (.spare u,true)

theorem pathAlt_left (ρ : Rotation g) (y : Port E × Bool) :
    startAlt ρ.prev (pathAlt ρ.next y) = y := by
  obtain ⟨p,j⟩ := y
  cases p with
  | prod d u i => cases j <;> cases u <;> simp [pathAlt, startAlt, ρ.left]
  | dup k u i =>
    obtain ⟨⟨d,v⟩,l⟩ := k
    cases j <;> cases u <;> cases v <;> cases l <;> simp [pathAlt, startAlt, ρ.left]
  | spare u => cases j <;> cases u <;> rfl

theorem pathAlt_right (ρ : Rotation g) (y : Port E × Bool) :
    pathAlt ρ.next (startAlt ρ.prev y) = y := by
  obtain ⟨p,j⟩ := y
  cases p with
  | prod d u i => cases j <;> cases u <;> rfl
  | dup k u i =>
    obtain ⟨o,l⟩ := k
    cases j <;> cases u <;> try (simp [pathAlt, startAlt]; done)
    have e := ρ.right o
    cases h : ρ.prev o with
    | mk d t =>
      rw [h] at e
      cases t <;> cases l <;> simp [pathAlt, startAlt, h, e]
  | spare u => cases j <;> cases u <;> rfl

/-- Reindex the free entrances by the ends of their H-paths. -/
def routes (ρ : Rotation g) (y : Port E × Bool) :=
  pathAlt ρ.next (startH ρ.prev y.1, y.2)

theorem routes_bijective (ρ : Rotation g) : Bijective (routes ρ) := by
  apply Bijective.comp (fromInverse (pathAlt_left ρ) (pathAlt_right ρ))
    (u := fun y : Port E × Bool => (startH ρ.prev y.1, y.2))
  refine fromInverse (g := fun y => (pathH ρ.next y.1, y.2)) ?_ ?_
  · intro y
    simp [pathH_right]
  · intro y
    simp [pathH_left]

theorem walkH (p : Port E) :
    Reach (H (s := s) n w) (headH p) (tailH (pathH n p)) := by
  have t : Reach (H (s := s) n w) (headH p) (headH p) := .refl
  cases p with
  | prod d j i => cases j <;> exact t.step
  | dup k j i =>
    obtain ⟨⟨d,u⟩,v⟩ := k
    cases j <;> cases u <;> cases v <;> first | exact t.step | exact t.step.step
  | spare u => exact t

theorem walkAlt (y : Port E × Bool) :
    Reach (alt (s := s) n w) (headAlt y) (tailAlt (pathAlt n y)) := by
  have t : Reach (alt (s := s) n w) (headAlt y) (headAlt y) := .refl
  obtain ⟨p,j⟩ := y
  cases p with
  | prod d u i =>
    cases j <;> cases u <;> first | exact t | exact t.step.step | exact t.step.step.step
  | dup k u i =>
    obtain ⟨⟨d,v⟩,l⟩ := k
    cases j <;> cases u <;> cases v <;> cases l <;>
      first | exact t | exact t.step | exact t.step.step | exact t.step.step.step |
              exact t.step.step.step.step.step
  | spare u => cases j <;> cases u <;> exact t

theorem stringH (p : Port E) :
    Reach (H (s := s) n w) (tailH p) (headH (w p)) := by
  have t : Reach (H (s := s) n w) (tailH p) (.first p) := by
    rw [← H_tail n w p]
    exact .step .refl
  have u := t.step
  cases h : s p
  · simp [H, second, h] at u
    exact u.step.step
  · simp [H, second, h] at u
    exact u.step

theorem firstAlt (p : Port E) (j : Bool) :
    Reach (alt (s := s) n w) (tailAlt (p,j)) (.first p,!j) := by
  cases j
  · simp only [tailAlt]
    rw [← J_tail n w p]
    exact .step .refl
  · simp only [tailAlt]
    rw [← H_tail n w p]
    exact .step .refl

theorem stringAlt (p : Port E) (j : Bool) :
    Reach (alt (s := s) n w) (tailAlt (p,j)) (headAlt (w p,s p ^^ j)) := by
  have u := (firstAlt (s := s) (n := n) (w := w) p j).step
  cases j <;> cases h : s p <;> simp [alt, H, J, second, h] at u ⊢
  all_goals first | exact u.step | exact u.step.step


/-- Every old point reaches one of the recorded H-ends. Thus there
is no closed component inside the partial table. -/
theorem hitH (x : Site s) : ∃ p, Reach (H n w) x (tailH p) := by
  have t : Reach (H n w) x x := .refl
  cases x with
  | prod d j i =>
    cases j with
    | A => exact ⟨.prod d false i,t⟩
    | B => exact ⟨.dup (n (d,false),false) false i,t.step⟩
    | C => exact ⟨_,walkH (.prod d false i)⟩
    | D => exact ⟨.prod d true i,t⟩
  | dup k j i =>
    cases j with
    | a => exact ⟨.dup k false i,t⟩
    | b => exact ⟨_,walkH (.dup k false i)⟩
    | c => exact ⟨.dup k true i,t⟩
  | es d i => exact ⟨_,walkH (.prod d true i)⟩
  | cs k i => exact ⟨_,walkH (.dup k true i)⟩
  | spare u => exact ⟨.spare u,t⟩
  | first p =>
    have u := t.step
    cases h : s p <;> simp [H, second, h] at u
    · exact ⟨_,u.step.step.trans (walkH (w p))⟩
    · exact ⟨_,u.step.trans (walkH (w p))⟩
  | middle p h => exact ⟨_,t.step.step.trans (walkH (w p))⟩
  | last p => exact ⟨_,t.step.trans (walkH (w p))⟩

private theorem hitCopy (k : Copy E) (i : Point) :
    ∃ p, Reach (alt (s := s) n w) (.dup k a i,false) (tailAlt p) := by
  have t : Reach (alt (s := s) n w) (.dup k a i,false) (.dup k a i,false) := .refl
  obtain ⟨o,j⟩ := k
  cases j
  · exact ⟨(.dup (o,true) true i,true),t.step⟩
  · obtain ⟨d,u⟩ := o
    cases u
    · exact ⟨(.dup (n (d,false),true) true i,true),t.step.step.step⟩
    · exact ⟨(.prod d true i,true),t.step⟩

private theorem hitLast (p : Port E) (j : Bool) :
    ∃ q, Reach (alt (s := s) n w) (.last p,j) (tailAlt q) := by
  have t : Reach (alt (s := s) n w) (.last p,j) (.last p,j) := .refl
  cases j
  · exact ⟨_,t.step.trans (walkAlt (w p,true))⟩
  · exact ⟨_,t.step.trans (walkAlt (w p,false))⟩

/-- Check both phases, including points strictly inside the old paths. -/
theorem hitAlt (y : Site s × Bool) : ∃ p, Reach (alt n w) y (tailAlt p) := by
  have t : Reach (alt n w) y y := .refl
  obtain ⟨x,j⟩ := y
  cases x with
  | prod d l i =>
    cases l <;> cases j
    · exact ⟨(.dup (n (d,false),false) true i,true),t.step⟩
    · exact ⟨(.prod d false i,true),t⟩
    · exact ⟨(.dup (n (d,true),false) true i,true),t.step⟩
    · exact ⟨(.dup (n (d,false),true) true i,true),t.step.step⟩
    · exact ⟨(.prod d true i,false),t⟩
    · exact ⟨(.dup (n (d,true),true) true i,true),t.step.step⟩
    · exact ⟨(.prod d false i,false),t⟩
    · exact ⟨(.prod d true i,true),t⟩
  | dup k l i =>
    cases l <;> cases j
    · exact hitCopy k i
    · exact ⟨(.dup k false i,true),t⟩
    · exact ⟨(.dup k true i,false),t⟩
    · obtain ⟨o,u⟩ := k
      cases u
      · obtain ⟨p,hp⟩ := hitCopy (s := s) (n := n) (w := w) (o,true) i
        exact ⟨p,t.step.trans hp⟩
      · obtain ⟨d,u⟩ := o
        cases u
        · exact ⟨(.prod d false i,false),t.step⟩
        · exact ⟨(.dup (n (d,true),false) true i,true),t.step.step⟩
    · exact ⟨(.dup k false i,false),t⟩
    · exact ⟨(.dup k true i,true),t⟩
  | es d i => cases j <;> first | exact ⟨_,walkAlt (.prod d true i,false)⟩ |
      exact ⟨_,walkAlt (.prod d true i,true)⟩
  | cs k i => cases j <;> first | exact ⟨_,walkAlt (.dup k true i,false)⟩ |
      exact ⟨_,walkAlt (.dup k true i,true)⟩
  | spare u => cases j <;> first | exact ⟨_,walkAlt (.spare u,false)⟩ |
      exact ⟨_,walkAlt (.spare u,true)⟩
  | first p =>
    have v := t.step
    cases j <;> cases h : s p <;> simp [alt, H, J, second, h] at v
    · obtain ⟨q,hq⟩ := hitLast (s := s) (n := n) (w := w) p false
      exact ⟨q,v.step.trans hq⟩
    · obtain ⟨q,hq⟩ := hitLast (s := s) (n := n) (w := w) p true
      exact ⟨q,v.trans hq⟩
    · obtain ⟨q,hq⟩ := hitLast (s := s) (n := n) (w := w) p true
      exact ⟨q,v.step.trans hq⟩
    · obtain ⟨q,hq⟩ := hitLast (s := s) (n := n) (w := w) p false
      exact ⟨q,v.trans hq⟩
  | middle p h =>
    obtain ⟨q,hq⟩ := hitLast (s := s) (n := n) (w := w) p (!j)
    cases j <;> exact ⟨q,t.step.trans hq⟩
  | last p => exact hitLast p j


private theorem liftFull {α β : Type} {f : α → α} {r : β → β}
    (xs : List α) (all : ∀ i, i ∈ xs) (inj : Function.Injective f)
    (tail : β → α) (hits : ∀ i, ∃ p, Reach f i (tail p))
    (step : ∀ p, Reach f (tail p) (tail (r p))) (full : Full r) : Full f := by
  intro i j
  obtain ⟨p,hp⟩ := hits i
  obtain ⟨q,hq⟩ := hits j
  refine hp.trans (Reach.trans ?_ (hq.symm xs all inj))
  have e := full p q
  clear hq
  induction e with
  | refl => exact .refl
  | step _ ih => exact ih.trans (step _)

theorem fullH (xs : List (Site s)) (all : ∀ i, i ∈ xs)
    (hi : Function.Injective (H (s := s) n w)) (full : Full (pathH n ∘ w)) :
    Full (H (s := s) n w) :=
  liftFull xs all hi tailH hitH (fun p => (stringH p).trans (walkH (w p))) full

theorem alt_inj (hi : Function.Injective (H (s := s) n w))
    (ji : Function.Injective (J (s := s) n w)) :
    Function.Injective (alt (s := s) n w) := by
  rintro ⟨x,u⟩ ⟨y,v⟩
  cases u <;> cases v <;> simp [alt]
  · exact fun h => ji h
  · exact fun h => hi h

theorem fullAlt (xs : List (Site s)) (all : ∀ i, i ∈ xs)
    (hi : Function.Injective (H (s := s) n w)) (ji : Function.Injective (J (s := s) n w))
    (full : Full (fun y : Port E × Bool => pathAlt n (w y.1,s y.1 ^^ y.2))) :
    Full (alt (s := s) n w) := by
  refine liftFull _ (twoCover xs all) (alt_inj hi ji) tailAlt hitAlt ?_ full
  rintro ⟨p,j⟩
  exact (stringAlt p j).trans (walkAlt (w p,s p ^^ j))

/-- Taking two alternating steps, starting in phase false, applies HJ. -/
theorem projectAlt (h : Full (alt (s := s) n w)) : Full (H (s := s) n w ∘ J n w) := by
  intro i j
  let f := H (s := s) n w ∘ J n w
  have inv (y : Site s × Bool) (p : Reach (alt n w) (i,false) y) :
      if y.2 then ∃ x, Reach f i x ∧ J n w x = y.1 else Reach f i y.1 := by
    induction p with
    | refl => exact Reach.refl
    | @step y _ ih =>
      obtain ⟨x,u⟩ := y
      cases u
      · exact ⟨x,ih,rfl⟩
      · change ∃ z, Reach f i z ∧ J n w z = x at ih
        obtain ⟨z,hz,rfl⟩ := ih
        exact hz.step
  exact inv (j,false) (h (i,false) (j,false))

theorem completion (ρ : Rotation g) (ps : List (Port E)) (ports : ∀ p, p ∈ ps)
    (sites : ∀ s : Port E → Bool, ∃ xs : List (Site s), ∀ i, i ∈ xs) :
    ∃ (w : Port E → Port E) (s : Port E → Bool), Bijective w ∧
      Full (H (s := s) ρ.next w) ∧ Full (H (s := s) ρ.next w ∘ J ρ.next w) := by
  classical
  obtain ⟨u,s,bu,fu,fa⟩ := complete _ ps ports (routes ρ) (routes_bijective ρ)
    (.spare false) (.spare true) (by simp) rfl rfl rfl rfl
  obtain ⟨xs,all⟩ := sites s
  let w := startH ρ.prev ∘ u
  have bw : Bijective w := Bijective.comp (fromInverse (pathH_right ρ) (pathH_left ρ)) bu
  have e : pathH ρ.next ∘ w = u := funext fun _ => pathH_right ρ _
  obtain ⟨bh,bj⟩ := tables ρ bw s
  refine ⟨w,s,bw,fullH xs all bh.1 (e.symm ▸ fu), ?_⟩
  exact projectAlt (fullAlt xs all bh.1 bj.1 fa)

#print axioms routes_bijective
#print axioms hitH
#print axioms hitAlt
#print axioms completion

end GraphSlots
