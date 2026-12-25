import ProfileMarks
import ProfileWord
import ProfileCoreCost
import ProfileCorePaths

/-! Public routing on the normalized exits. The lists of length one
contribute 120T head cycles and 16T source cycles. An unused occurrence
contributes four cycles, and each comparison replaces four occurrences. -/
namespace Count.Profile.Schedule
open Route Core GraphSAT FourPositions
open GraphLabels (Labelling)
open GraphSlots (Motion Directed Copy Occ vertex)
variable {T u k : Nat} {V E : Type}

abbrev Ed (T : Nat) := Fin T × Pos
abbrev Heads (T : Nat) := (Directed (Ed T) ⊕ Copy (Ed T)) × Point

def heads (T : Nat) := single (Heads T)

theorem heads_cost (T : Nat) : Cost ((heads T).States id) (120*T) := by
  apply once id (fun _ => rfl)
  apply identity_cost
  let l := GraphSlots.cross (Lift.Cover.fin T) positions
  let d := GraphSlots.cross l GraphSlots.bits
  let c := GraphSlots.cross (GraphSlots.cross d GraphSlots.bits) GraphSlots.bits
  refine ⟨GraphSlots.cross (combine d c) GraphSlots.points,?_⟩
  simp only [c,d,l,GraphSlots.cross_length,combine_length]
  change ((Lift.Cover.fin T).xs.length * 3 * 2 +
    (Lift.Cover.fin T).xs.length * 3 * 2 * 2 * 2) * 4 = _
  rw [show (Lift.Cover.fin T).xs.length = T from List.length_ofFn]
  omega

def productSources (T : Nat) :=
  many (Fin T) (many Pos (many Bool (single Point)))

def sourceAction (m : Motion (Ed T)) :=
  along (fun i => along (fun j => along (fun b => m.edgeSource ((i,j),b))))

section
variable {g : E → Bool → V} {r : Fin T → E}

private theorem src (zero : AllSix g) (y : Labelling g) (e : E) :
    Cost ((many Bool (single Point)).States
      (along fun b => (motion g y.val).edgeSource (e,b)))
      (sources (lab (y.val (g e false))) (lab (y.val (g e true)))) := by
  let a := lab (y.val (g e false))
  let b := lab (y.val (g e true))
  have ne : a.1 ≠ b.1 := (y.property e).2
  refine Cost.congr ?_ (manyIso _ _).symm
  unfold sources
  apply Cube.both
  · simp only [motion,role_lab zero]
    exact once _ (fun i => (edge_orders a b i).2 ne) (cost_edgeSource a b)
  · simp only [motion,role_lab zero]
    exact once _ (fun i => (edge_orders b a i).2 (Ne.symm ne)) (cost_edgeSource b a)

theorem source_cost (zero : AllSix (triangles g r)) (y : Labelling (triangles g r)) :
    Cost ((productSources T).States (sourceAction (motion (triangles g r) y.val))) (16*T) := by
  refine Cost.congr (cost_all ?_) (manyIso _ _).symm
  intro i
  let a := lab (y.val (.inl (g (r i) false)))
  let b := lab (y.val (.inl (g (r i) true)))
  let c := lab (y.val (.inr i))
  have sum := (triangle_totals a b c (y.property (i,.left)).2
    (y.property (i,.mid)).2 (y.property (i,.right)).2).2
  have eq : 16 = sources a b + sources b c + sources c a := by omega
  rw [eq]
  refine Cost.congr ?_ (manyIso _ _).symm
  apply Cube.triple
  · exact src zero y (i,.left)
  · exact src zero y (i,.mid)
  · exact src zero y (i,.right)

end

abbrev Allocation (T u k : Nat) :=
  Iso (Fin u ⊕ Fin k × Bool × Bool) (Occ (Ed T))

abbrev Free (u : Nat) := Fin u × Bool × Point
abbrev Used (k : Nat) := Fin k × Eight × Point

def base (T u k : Nat) :=
  ((heads T).disjoint (productSources T)).disjoint
    ((many (Fin u) pair).disjoint (many (Fin k) Eight.wiring))

def sourcesIso (e : Allocation T u k) :
    Iso (Free u ⊕ Used k) (Copy (Ed T) × Point) where
  toFun
    | .inl (j,b,x) => ((e.toFun (.inl j),b),x)
    | .inr (j,i,x) =>
      let q := Eight.tag.toFun i
      ((e.toFun (.inr (j,q.1,q.2.1)),q.2.2),x)
  invFun v :=
    match e.invFun v.1.1 with
    | .inl j => .inl (j,v.1.2,v.2)
    | .inr (j,b,c) => .inr (j,Eight.tag.invFun (b,c,v.1.2),v.2)
  left v := by
    rcases v with ⟨j,b,x⟩ | ⟨j,i,x⟩
    · simp [e.left]
    · simp [e.left,Eight.tag.left]
  right v := by
    rcases v with ⟨⟨o,b⟩,x⟩
    obtain ⟨w,rfl⟩ := e.surj o
    rcases w with j | ⟨j,c,d⟩ <;> simp [e.left,Eight.tag.right]

def portIso (e : Allocation T u k) :
    Iso ((Heads T ⊕ Fin T × Pos × Bool × Point) ⊕ Free u ⊕ Used k) (Port (Ed T)) where
  toFun
    | .inl (.inl (.inl d,x)) => .prod d false x
    | .inl (.inl (.inr c,x)) => .dup c false x
    | .inl (.inr (i,j,b,x)) => .prod ((i,j),b) true x
    | .inr v => .dup ((sourcesIso e).toFun v).1 true ((sourcesIso e).toFun v).2
  invFun
    | .prod d false x => .inl (.inl (.inl d,x))
    | .dup c false x => .inl (.inl (.inr c,x))
    | .prod ((i,j),b) true x => .inl (.inr (i,j,b,x))
    | .dup c true x => .inr ((sourcesIso e).invFun (c,x))
  left v := by
    rcases v with (⟨d|c,x⟩ | v) | v
    · rfl
    · rfl
    · rfl
    · exact congrArg Sum.inr ((sourcesIso e).left v)
  right v := by
    rcases v with ⟨d,j,x⟩ | ⟨c,j,x⟩
    · cases j <;> rfl
    · cases j
      · rfl
      · exact congrArg (fun w => Port.dup w.1 true w.2) ((sourcesIso e).right (c,x))

def wiring (e : Allocation T u k) : Route (Port (Ed T)) := (base T u k).rename (portIso e)

theorem same_res (e : Allocation T u k) (m : Motion (Ed T)) (i : Port (Ed T)) :
    (wiring e).res (normalized m i) = (wiring e).res i := by
  rcases i with ⟨d,j,x⟩ | ⟨c,j,x⟩
  · cases j <;> rfl
  · cases j
    · rfl
    · rcases c with ⟨o,b⟩
      obtain ⟨v,rfl⟩ := e.surj o
      cases v <;> simp only [wiring,rename,portIso,sourcesIso,e.left,normalized] <;> rfl

open TreeTime
variable {a : Net} {L : List a.V} (M : Marks a L)

abbrev netGraph := triangles (graph (formula a).f) M.r

def unused (y : Decorated a M.r) (j : Fin M.u) :=
  lab (y.val (vertex (netGraph M) (M.e.toFun (.inl j))))

def wireLabel (y : Decorated a M.r) (i : Fin L.length) :=
  lab (y.val (.inl (lit (.inl (L.get i)) false)))

def refLabel (y : Decorated a M.r) :=
  lab (y.val (.inl (palette .mid)))

def marked (y : Decorated a M.r) (i : Fin L.length) :=
  Eight.actions (wireLabel M y i) (refLabel M y)

def actions (y : Decorated a M.r) :=
  Sum.map (Sum.map (id : Heads M.T → Heads M.T)
    (sourceAction (motion (netGraph M) y.val)))
    (Sum.map (along fun j => twin (unused M y j)) (along (marked M y)))

theorem acts (y : Decorated a M.r) (v) :
    normalized (motion (netGraph M) y.val) ((portIso M.e).toFun v) =
      (portIso M.e).toFun (actions M y v) := by
  have zero := decorated_zero a M.r M.onto
  rcases v with (⟨d|c,x⟩ | ⟨i,j,b,x⟩) | (⟨j,b,x⟩ | ⟨j,t,x⟩)
  · rfl
  · rfl
  · rfl
  · simp only [actions,portIso,Sum.map_inr,Sum.map_inl,sourcesIso,
      normalized,motion,role_lab zero]
    rfl
  · simp only [actions,portIso,Sum.map_inr,sourcesIso,normalized,motion,role_lab zero,
      show netGraph M = triangles (graph (formula a).f) M.r from rfl, M.spec]
    cases t <;> rfl

def markTotal (y : Decorated a M.r) :=
  (L.map fun v => cycles (block a M.r y v)).sum

theorem mark_cost (y : Decorated a M.r) :
    Cost ((many (Fin L.length) Eight.wiring).States (along (marked M y))) (markTotal M y) := by
  have he : markTotal M y =
      (List.ofFn fun i : Fin L.length => cycles (U (wireLabel M y i) (refLabel M y))).sum := by
    have d := List.map_ofFn (f := fun i : Fin L.length => L[i.val])
      (g := fun v => cycles (block a M.r y v))
    rw [List.ofFn_getElem] at d
    exact congrArg List.sum d
  rw [he]
  refine Cost.congr (cost_sum _ ?_) (manyIso _ _).symm
  exact fun i => Eight.word_cost _ _

def total (y : Decorated a M.r) := (120*M.T+16*M.T) + (4*M.u+markTotal M y)

theorem normalized_cost (y : Decorated a M.r) :
    Cost ((wiring M.e).States (normalized (motion (netGraph M) y.val))) (total M y) := by
  refine Cost.congr ?_ (renameIso _ _ _ _ (acts M y)).symm
  exact join (join (heads_cost _) (source_cost (decorated_zero a M.r M.onto) y))
    (join (Cost.congr (cost_all (fun j => pair_cost (unused M y j))) (manyIso _ _).symm)
      (mark_cost M y))

theorem total_score (y : Decorated a M.r) :
    total M y + 12*L.length + 2*ones a L (wire a M.r y) = 184*M.T := by
  have h := block_sum a M.r y L
  have c := M.count
  unfold total markTotal
  omega

#print axioms normalized_cost
#print axioms total_score
end Count.Profile.Schedule
