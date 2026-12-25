import ProfileRoutingBase

/-! The open twisted graph of profile-realization.md. Exits retain their
individual port indices. Relays and singleton strings are external. -/
namespace Count.Profile.Core
open FourPositions Completion
open GraphSlots (Directed Occ Copy Rotation Slot back z_back back_z fromInverse)
open GraphSlots.Slot
open Routing (close Walk)

variable {E V : Type} {g : E → Bool → V}

inductive Port (E : Type) where
  | prod (d : Directed E) (side : Bool) (i : Point)
  | dup (k : Copy E) (side : Bool) (i : Point)
  deriving DecidableEq

inductive Site (E : Type) where
  | prod (d : Directed E) (slot : Point) (i : Point)
  | dup (k : Copy E) (slot : Slot) (i : Point)
  | es (d : Directed E) (i : Point)
  | cs (k : Copy E) (i : Point)
  deriving DecidableEq

inductive Part (E : Type) where
  | prod (d : Directed E)
  | dup (k : Copy E)
  | es (d : Directed E)
  | cs (k : Copy E)
  deriving DecidableEq

open Point

def part : Site E → Part E
  | .prod d _ _ => .prod d
  | .dup k _ _ => .dup k
  | .es d _ => .es d
  | .cs k _ => .cs k

def tailH : Port E → Site E
  | .prod d false i => .prod d A i
  | .prod d true i => .prod d Point.D i
  | .dup k false i => .dup k a i
  | .dup k true i => .dup k c i

def tailJ : Port E → Site E
  | .prod d false i => .prod d Point.D i
  | .prod d true i => .prod d C i
  | .dup k false i => .dup k c i
  | .dup k true i => .dup k b i

def headH : Port E → Site E
  | .prod d false i => .prod d C i
  | .prod d true i => .es d i
  | .dup k false i => .dup k b i
  | .dup k true i => .cs k i

def headJ : Port E → Site E
  | .prod d false i => .prod d A i
  | .prod d true i => .es d i
  | .dup k false i => .dup k a i
  | .dup k true i => .cs k i

variable (n : Occ E → Occ E)

def intoH (k : Copy E) (i : Point) : Site E :=
  if k.2 then .prod k.1.1 (if k.1.2 then B else Point.D) i else .dup (k.1,true) a i

def intoJ (k : Copy E) (i : Point) : Site E :=
  if k.2 then .prod k.1.1 (if k.1.2 then Point.D else B) i else .dup (k.1,true) c (Profile.D i)

/-- The H-table. The second copy sends its variable to one of the
two remaining square slots of a product. -/
def H : Site E → Site E ⊕ Port E
  | .prod d A i => .inr (.prod d false i)
  | .prod d B i => .inl (.dup (n (d,false),false) a i)
  | .prod d C i => .inl (.dup (n (d,true),false) a i)
  | .prod d Point.D i => .inr (.prod d true i)
  | .dup k a i => .inr (.dup k false i)
  | .dup k b i => .inl (intoH k i)
  | .dup k c i => .inr (.dup k true i)
  | .es d i => .inl (.prod d A i)
  | .cs k i => .inl (.dup k c i)

/-- Both connections touching the first copy carry the half turn. -/
def J : Site E → Site E ⊕ Port E
  | .prod d A i => .inl (.dup (n (d,false),false) c (Profile.D i))
  | .prod d B i => .inl (.dup (n (d,true),false) c (Profile.D i))
  | .prod d C i => .inr (.prod d true i)
  | .prod d Point.D i => .inr (.prod d false i)
  | .dup k a i => .inl (intoJ k i)
  | .dup k b i => .inr (.dup k true i)
  | .dup k c i => .inr (.dup k false i)
  | .es d i => .inl (.prod d C (back i))
  | .cs k i => .inl (.dup k b i)

theorem H_tail (p : Port E) : H n (tailH p : Site E) = .inr p := by
  cases p with
  | prod d t i | dup d t i => cases t <;> rfl

theorem J_tail (p : Port E) : J n (tailJ p : Site E) = .inr p := by
  cases p with
  | prod d t i | dup d t i => cases t <;> rfl

def core : Routing.Core (Site E) (Port E) (Part E) :=
  ⟨H n, J n, headH, headJ, part⟩

@[simp] theorem half_twice (i : Point) : Profile.D (Profile.D i) = i := by
  cases i <;> rfl

-- The inverse tables use the inverse occurrence permutation.
def revH : Site E ⊕ Port E → Site E ⊕ Port E
  | .inl (.prod d A i) => .inl (.es d i)
  | .inl (.prod d B i) => .inl (.dup ((d,true),true) b i)
  | .inl (.prod d C i) => .inr (.prod d false i)
  | .inl (.prod d Point.D i) => .inl (.dup ((d,false),true) b i)
  | .inl (.dup k a i) =>
    .inl (if k.2 then .dup (k.1,false) b i else .prod (n k.1).1 (if (n k.1).2 then C else B) i)
  | .inl (.dup k b i) => .inr (.dup k false i)
  | .inl (.dup k c i) => .inl (.cs k i)
  | .inl (.es d i) => .inr (.prod d true i)
  | .inl (.cs k i) => .inr (.dup k true i)
  | .inr p => .inl (tailH p)

def revJ : Site E ⊕ Port E → Site E ⊕ Port E
  | .inl (.prod d A i) => .inr (.prod d false i)
  | .inl (.prod d B i) => .inl (.dup ((d,false),true) a i)
  | .inl (.prod d C i) => .inl (.es d (z i))
  | .inl (.prod d Point.D i) => .inl (.dup ((d,true),true) a i)
  | .inl (.dup k a i) => .inr (.dup k false i)
  | .inl (.dup k b i) => .inl (.cs k i)
  | .inl (.dup k c i) =>
    .inl (if k.2 then .dup (k.1,false) a (Profile.D i) else .prod (n k.1).1 (if (n k.1).2 then B else A) (Profile.D i))
  | .inl (.es d i) => .inr (.prod d true i)
  | .inl (.cs k i) => .inr (.dup k true i)
  | .inr p => .inl (tailJ p)

variable {n} {r : Occ E → Occ E}

theorem leftH (ln : ∀ o, r (n o) = o) (x : Site E ⊕ Port E) :
    revH r (close (H n) headH x) = x := by
  rcases x with (⟨d,t,i⟩ | ⟨k,t,i⟩ | ⟨d,i⟩ | ⟨k,i⟩) | (⟨d,t,i⟩ | ⟨k,t,i⟩)
  · cases t <;> simp [close, H, revH, tailH, ln]
  · obtain ⟨⟨d,u⟩,b'⟩ := k
    cases t <;> cases b' <;> cases u <;> simp [close, H, revH, intoH, tailH]
  · simp [close, H, revH]
  · rfl
  · cases t <;> rfl
  · cases t <;> rfl

theorem rightH (rn : ∀ o, n (r o) = o) (x : Site E ⊕ Port E) :
    close (H n) headH (revH r x) = x := by
  rcases x with (⟨d,t,i⟩ | ⟨k,t,i⟩ | ⟨d,i⟩ | ⟨k,i⟩) | p
  · cases t <;> simp [close, H, revH, intoH, headH]
  · obtain ⟨o,u⟩ := k
    cases t <;> cases u <;> simp [close, H, revH, intoH, headH]
    cases h : r o with
    | mk d j =>
      have e := rn o
      rw [h] at e
      cases j <;> simp [e]
  · rfl
  · rfl
  · exact H_tail n p

theorem leftJ (ln : ∀ o, r (n o) = o) (x : Site E ⊕ Port E) :
    revJ r (close (J n) headJ x) = x := by
  rcases x with (⟨d,t,i⟩ | ⟨k,t,i⟩ | ⟨d,i⟩ | ⟨k,i⟩) | (⟨d,t,i⟩ | ⟨k,t,i⟩)
  · cases t <;> simp [close, J, revJ, tailJ, ln]
  · obtain ⟨⟨d,u⟩,b'⟩ := k
    cases t <;> cases b' <;> cases u <;> simp [close, J, revJ, intoJ, tailJ]
  · simp [close, J, revJ]
  · rfl
  · cases t <;> rfl
  · cases t <;> rfl

theorem rightJ (rn : ∀ o, n (r o) = o) (x : Site E ⊕ Port E) :
    close (J n) headJ (revJ r x) = x := by
  rcases x with (⟨d,t,i⟩ | ⟨k,t,i⟩ | ⟨d,i⟩ | ⟨k,i⟩) | p
  · cases t <;> simp [close, J, revJ, intoJ, headJ]
  · obtain ⟨o,u⟩ := k
    cases t <;> cases u <;> simp [close, J, revJ, intoJ, headJ]
    cases h : r o with
    | mk d j =>
      have e := rn o
      rw [h] at e
      cases j <;> simp [e]
  · rfl
  · rfl
  · exact J_tail n p

theorem tables (ρ : Rotation g) :
    Bijective (close (H ρ.next) headH) ∧ Bijective (close (J ρ.next) headJ) :=
  ⟨fromInverse (leftH ρ.left) (rightH ρ.right),
    fromInverse (leftJ ρ.left) (rightJ ρ.right)⟩

private theorem now {C P : Type} {f : C → C ⊕ P} {i p}
    (e : f i = .inr p) : ∃ q, Walk f i q := ⟨p, .stop e⟩

private theorem next {C P : Type} {f : C → C ⊕ P} {i j}
    (e : f i = .inl j) (h : ∃ p, Walk f j p) : ∃ p, Walk f i p :=
  h.elim fun p w => ⟨p, .step e w⟩

theorem out (x : Site E) : ∃ p, Walk (H n) x p := by
  rcases x with ⟨d,t,i⟩ | ⟨⟨⟨d,u⟩,v⟩,t,i⟩ | ⟨d,i⟩ | ⟨k,i⟩
  · cases t
    all_goals repeat first | exact now rfl | refine next rfl ?_
  · cases t <;> cases u <;> cases v
    all_goals repeat first | exact now rfl | refine next rfl ?_
  · exact ⟨_, .step rfl (.stop rfl)⟩
  · exact ⟨_, .step rfl (.stop rfl)⟩

theorem alt (x : Site E × Bool) : ∃ p, Walk (core n).alt x p := by
  rcases x with ⟨(⟨d,t,i⟩ | ⟨⟨⟨d,u⟩,v⟩,t,i⟩ | ⟨d,i⟩ | ⟨⟨⟨d,u⟩,v⟩,i⟩),j⟩
  · cases t <;> cases j
    all_goals repeat first | exact now rfl | refine next rfl ?_
  · cases t <;> cases u <;> cases v <;> cases j
    all_goals repeat first | exact now rfl | refine next rfl ?_
  · cases j
    all_goals repeat first | exact now rfl | refine next rfl ?_
  · cases u <;> cases v <;> cases j
    all_goals repeat first | exact now rfl | refine next rfl ?_

theorem good (ρ : Rotation g) : Routing.Good (core ρ.next) :=
  ⟨(tables ρ).1.1, (tables ρ).2.1, out, alt⟩

open GraphSlots (cross occCover copies cross_length points slots)

private theorem disjointAppend {α β : Type} (a : Lift.Cover α) {f : α → β} {ys : List β}
    (inj : Function.Injective f) (outside : ∀ i, f i ∉ ys) (nd : ys.Nodup) :
    (a.xs.map f ++ ys).Nodup := by
  refine List.pairwise_append.mpr
    ⟨List.Pairwise.map _ (fun _ _ h e => h (inj e)) a.nodup, nd, ?_⟩
  intro i hi j hj eq
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
  exact outside x (eq.symm ▸ hj)

def portCover (edges : Lift.Cover E) : Lift.Cover (Port E) where
  xs := (cross (occCover edges) points).xs.map (fun x => .prod x.1.1 x.1.2 x.2) ++
       ((cross (cross (copies edges) GraphSlots.bits) points).xs.map (fun x => .dup x.1.1 x.1.2 x.2) ++
        [])
  nodup := by
    refine disjointAppend _ (by rintro ⟨⟨d,k⟩,i⟩ ⟨⟨e,l⟩,j⟩ h; simpa [and_assoc] using h)
        (by intro i; simp) ?_
    refine disjointAppend _ (by rintro ⟨⟨d,k⟩,i⟩ ⟨⟨e,l⟩,j⟩ h; simpa [and_assoc] using h)
        (by intro i; simp) ?_
    simp
  all p := by
    cases p with
    | prod d k i => exact List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨((d,k),i), (cross _ _).all _, rfl⟩))
    | dup k j i => exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl
        (List.mem_map.mpr ⟨((k,j),i), (cross _ _).all _, rfl⟩))))

theorem ports (edges : Lift.Cover E) :
    (portCover edges).xs.length = 80 * edges.xs.length := by
  simp only [portCover, List.length_append, List.length_map, copies, occCover, cross_length]
  simp [GraphSlots.bits, points]
  omega

def siteCover (edges : Lift.Cover E) : Lift.Cover (Site E) where
  xs := (cross (cross (cross edges GraphSlots.bits) points) points).xs.map (fun x => .prod x.1.1 x.1.2 x.2) ++
       ((cross (cross (copies edges) slots) points).xs.map (fun x => .dup x.1.1 x.1.2 x.2) ++
       ((cross (cross edges GraphSlots.bits) points).xs.map (fun x => .es x.1 x.2) ++
       ((cross (copies edges) points).xs.map (fun x => .cs x.1 x.2) ++
        [])))
  nodup := by
    refine disjointAppend _ (by rintro ⟨⟨d,k⟩,i⟩ ⟨⟨e,l⟩,j⟩ h; simpa [and_assoc] using h)
      (by intro i; simp) ?_
    refine disjointAppend _ (by rintro ⟨⟨d,k⟩,i⟩ ⟨⟨e,l⟩,j⟩ h; simpa [and_assoc] using h)
      (by intro i; simp) ?_
    refine disjointAppend _ (by rintro ⟨d,k⟩ ⟨e,l⟩ h; simpa using h)
      (by intro i; simp) ?_
    refine disjointAppend _ (by rintro ⟨d,k⟩ ⟨e,l⟩ h; simpa using h)
      (by intro i; simp) ?_
    simp
  all x := by
    simp only [List.mem_append]
    cases x with
    | prod d k i => exact .inl (List.mem_map.mpr ⟨((d,k),i), (cross _ _).all _, rfl⟩)
    | dup k j i => exact .inr (.inl (List.mem_map.mpr ⟨((k,j),i), (cross _ _).all _, rfl⟩))
    | es d i => exact .inr (.inr (.inl (List.mem_map.mpr ⟨(d,i), (cross _ _).all _, rfl⟩)))
    | cs k i => exact .inr (.inr (.inr (.inl (List.mem_map.mpr ⟨(k,i), (cross _ _).all _, rfl⟩))))

theorem sites (edges : Lift.Cover E) :
    (siteCover edges).xs.length = 168 * edges.xs.length := by
  simp only [siteCover, List.length_append, List.length_map, copies, occCover, cross_length]
  simp [GraphSlots.bits, points, slots]
  omega

#print axioms ports
#print axioms sites
#print axioms tables
#print axioms good
end Count.Profile.Core
