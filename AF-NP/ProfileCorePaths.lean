import ProfileCoreLabels
import ProfileCoreRotation
import ProfileRoutingPaths

/-! The partial xH paths. Their lengths and exit slots agree for all
solutions, even when the exit position depends on the label. -/
namespace Count.Profile.Core
open FourPositions
open GraphSlots (Motion Directed Occ Copy Rotation)
open GraphLabels (Labelling)
open Routing (Steps Walk)
variable {E V : Type} {g : E → Bool → V} {n : Occ E → Occ E}

def advance (n : Occ E → Occ E) (d : Directed E) : Directed E :=
  (n ((n (d,false)).1,true)).1

def track (n : Occ E → Occ E) (m : Motion E) : Port E → Port E
  | .prod d false i => .prod d true i
  | .prod d true i => .prod (advance n d) false (m.edgeSource d i)
  | .dup k false i => .dup k true i
  | .dup k true i => .dup k false (m.copySource k i)

def len : Port E → Nat
  | .prod _ false _ | .dup _ false _ => 1
  | .prod _ true _ => 8
  | .dup _ true _ => 2

def go (n : Occ E → Occ E) (m : Motion E) (i : Site E) :=
  Sum.map (act m) id (H n i)

theorem Alternates.follow (ha : Alternates n) (d : Directed E) (j : Bool) :
    ∃ e, n (d,j) = (e,!j) :=
  ⟨(n (d,j)).1, Prod.ext rfl (ha _)⟩

theorem long {m : Motion E} (h : Diagram n m) (ha : Alternates n)
    (d : Directed E) (i : Point) :
    Steps (go n m) (.es d i) (.prod (advance n d) false i) 8 := by
  obtain ⟨e,he⟩ := ha.follow d false
  obtain ⟨f,hf⟩ := ha.follow e true
  change n (d,false) = (e,true) at he
  change n (e,true) = (f,false) at hf
  refine .step rfl (.step rfl (.step rfl ?_))
  change Steps (go n m) (.dup (n (d,false),true) .b
    (m.copy (n (d,false),true) (m.copy (n (d,false),false) (m.role (d,false) i)))) _ 5
  rw [h.leaving,he]
  refine .step rfl ?_
  change Steps (go n m) (.prod e .C (m.role (e,true) (m.copy ((e,true),true) (D i)))) _ 4
  rw [h.entering]
  refine .step rfl (.step rfl ?_)
  change Steps (go n m) (.dup (n (e,true),true) .b
    (m.copy (n (e,true),true) (m.copy (n (e,true),false) (D i)))) _ 2
  simp only [h.between,half_twice,advance,he,hf]
  exact .step rfl (.stop rfl)

theorem steps {m : Motion E} (h : Diagram n m) (ha : Alternates n) (p : Port E) :
    Steps (go n m) (act m (headH p)) (track n m p) (len p) := by
  cases p with
  | prod d j i =>
    cases j
    · exact .stop rfl
    · exact long h ha _ _
  | dup k j i =>
    cases j
    · exact .stop rfl
    · exact .step rfl (.stop rfl)

theorem paths {ρ : Rotation g} (ha : Alternates ρ.next)
    (zero : AllSix g) (x : Labelling g) (p : Port E) :
    Steps ((core ρ.next).xH (solution ρ zero x).val)
      ((solution ρ zero x).val.f (headH p)) (track ρ.next (motion g x.val) p) (len p) :=
  steps (diagram ρ zero x) ha p

private theorem next_go {m : Motion E} {i j} (e : go n m i = .inl j)
    (h : ∃ p, Walk (go n m) j p) : ∃ p, Walk (go n m) i p :=
  h.elim fun p w => ⟨p, .step e w⟩

/-- All partial xH paths exit. This uses only the alternating order,
even if the coordinate actions have no algebraic properties. -/
theorem go_out (ha : Alternates n) (m : Motion E) (i : Site E) :
    ∃ p, Walk (go n m) i p := by
  have third (d : Directed E) (j : Point) : ∃ p, Walk (go n m) (.prod d .C j) p := by
    obtain ⟨e,he⟩ := ha.follow d true
    refine next_go rfl (next_go rfl ?_)
    change ∃ p, Walk (go n m) (.dup (n (d,true),true) .b _) p
    rw [he]
    exact ⟨_, .step rfl (.stop rfl)⟩
  have second (d : Directed E) (j : Point) : ∃ p, Walk (go n m) (.prod d .B j) p := by
    obtain ⟨e,he⟩ := ha.follow d false
    refine next_go rfl (next_go rfl ?_)
    change ∃ p, Walk (go n m) (.dup (n (d,false),true) .b _) p
    rw [he]
    exact next_go rfl (third _ _)
  rcases i with ⟨d,t,j⟩ | ⟨⟨⟨d,u⟩,v⟩,t,j⟩ | ⟨d,j⟩ | ⟨k,j⟩
  · cases t
    · exact ⟨_,.stop rfl⟩
    · exact second d j
    · exact third d j
    · exact ⟨_,.stop rfl⟩
  · cases t <;> cases u <;> cases v
    all_goals first
      | exact ⟨_,.stop rfl⟩
      | exact ⟨_,.step rfl (.stop rfl)⟩
      | exact ⟨_,.step rfl (.step rfl (.stop rfl))⟩
      | exact next_go rfl (third _ _)
      | exact next_go rfl (next_go rfl (third _ _))
  · exact next_go rfl (second _ _)
  · exact ⟨_,.step rfl (.stop rfl)⟩

theorem xout {ρ : Rotation g} (ha : Alternates ρ.next)
    (zero : AllSix g) (x : Labelling g) (i : Site E) :
    ∃ p, Walk ((core ρ.next).xH (solution ρ zero x).val) i p :=
  go_out ha (motion g x.val) i

/-- Follow two steps in an alternating order. On first roles the
resulting motion uses only the directed edge index. -/
theorem advance_eq (ha : Alternates n) (d : Directed E) :
    n (n (d,false)) = (advance n d,false) := by
  obtain ⟨e,he⟩ := ha.follow d false
  obtain ⟨f,hf⟩ := ha.follow e true
  simp only [advance,he,Bool.not_false,hf,Bool.not_true]

theorem prev_alt {ρ : Rotation g} (ha : Alternates ρ.next) : Alternates ρ.prev := by
  intro o
  have e := ha (ρ.prev o)
  rw [ρ.right] at e
  rw [e,Bool.not_not]

private theorem advance_inverse {r : Occ E → Occ E}
    (ln : ∀ o, r (n o) = o) (ha : Alternates n) (hb : Alternates r) (d : Directed E) :
    advance r (advance n d) = d := by
  have e := advance_eq hb (advance n d)
  rw [← advance_eq ha,ln,ln] at e
  exact (Prod.mk.inj e).1.symm

def adjust (k : Copy E) (i : Point) := if k.2 then i else D i

@[simp] theorem adjust_twice (k : Copy E) (i : Point) : adjust k (adjust k i) = i := by
  simp only [adjust]
  split <;> simp

private def send (r : Occ E → Occ E) : Port E → Port E
  | .prod d true i => .prod d false i
  | .prod d false i => .prod (advance r d) true i
  | .dup k true i => .dup k false i
  | .dup k false i => .dup k true (adjust k i)

private def unsend (n : Occ E → Occ E) : Port E → Port E
  | .prod d false i => .prod d true i
  | .prod d true i => .prod (advance n d) false i
  | .dup k false i => .dup k true i
  | .dup k true i => .dup k false (adjust k i)

/-- The default public closure. A half turn on the first copy cancels
the extra half turn in the first copy source. -/
def normalize (ρ : Rotation g) (ha : Alternates ρ.next) : Lift.Perm (Port E) where
  f := send ρ.prev
  g := unsend ρ.next
  left p := by
    rcases p with ⟨d,j,i⟩ | ⟨k,j,i⟩
    · cases j <;> simp [unsend,send,advance_inverse ρ.right (prev_alt ha) ha]
    · cases j <;> simp [unsend,send]
  right p := by
    rcases p with ⟨d,j,i⟩ | ⟨k,j,i⟩
    · cases j <;> simp [unsend,send,advance_inverse ρ.left ha (prev_alt ha)]
    · cases j <;> simp [unsend,send]

def normalized (m : Motion E) : Port E → Port E
  | .prod d false i => .prod d false i
  | .prod d true i => .prod d true (m.edgeSource d i)
  | .dup k false i => .dup k false i
  | .dup k true i => .dup k true (m.role k.1 i)

theorem normalize_track {ρ : Rotation g} (ha : Alternates ρ.next) {m : Motion E}
    (h : Diagram ρ.next m) (p : Port E) :
    (normalize ρ ha).f (track ρ.next m p) = normalized m p := by
  rcases p with ⟨d,j,i⟩ | ⟨k,j,i⟩
  · cases j <;> simp [normalize,send,track,normalized,advance_inverse ρ.left ha (prev_alt ha)]
  · cases j
    · rfl
    · change Port.dup k true (adjust k (m.copySource k i)) = .dup k true (m.role k.1 i)
      rw [← GraphSlots.inverse_eq (h.copySquare k) (h.copyTest k)]
      obtain ⟨o,j⟩ := k
      cases j
      · change Port.dup _ _ (D (m.copy (o,false) i)) = _
        rw [← h.first,Function.comp_apply,half_twice]
      · rw [h.second]
        rfl

theorem normalized_len (m : Motion E) (p : Port E) :
    len (normalized m p) = len p := by
  rcases p with ⟨d,j,i⟩ | ⟨k,j,i⟩ <;> cases j <;> rfl

theorem normalize_len {ρ : Rotation g} (ha : Alternates ρ.next)
    (m : Motion E) (p : Port E) :
    len ((normalize ρ ha).f (track ρ.next m p)) = len p := by
  rcases p with ⟨d,j,i⟩ | ⟨k,j,i⟩ <;> cases j <;> rfl

#print axioms normalize_track
#print axioms normalize_len
#print axioms paths
#print axioms xout
end Count.Profile.Core
