import GraphReduction

/-!
The 3-SAT starting point of Section 177. A formula is a table with three
signed variables per clause, allowing repeated variables. A true sign
negates the variable. The graph uses only the formula as input.
-/
namespace GraphSAT
open FourPositions Colour GraphSlots
variable {V C α β : Type}

inductive Pos where
  | left | mid | right
  deriving DecidableEq
open Pos

def three (x y z : α) : Pos → α
  | left => x
  | mid => y
  | right => z

def next := three mid right left

abbrev Formula (V C : Type) := C → Pos → V × Bool
abbrev Name (V C : Type) := V ⊕ C
abbrev Test (C : Type) := C × Bool

def evalLit (a : V → Bool) (x : V × Bool) := a x.1 ^^ x.2

def Sat (f : Formula V C) : Prop :=
  ∃ a : V → Bool, ∀ c, evalLit a (f c left) = true ∨
    evalLit a (f c mid) = true ∨ evalLit a (f c right) = true

def nae (v : Pos → Bool) := ¬ (v left = v mid ∧ v mid = v right)

def values (f : Formula V C) (a : Name V C → Bool) (q : Test C) : Pos → Bool :=
  let v i := evalLit (fun x => a (.inl x)) (f q.1 i)
  let t := a (.inr q.1)
  if q.2 then three (!t) (v right) false else three (v left) (v mid) t

def aux (x y : Bool) : Bool := if x = y then !x else false

theorem clause_intro (x y z : Bool) :
    x = true ∨ y = true ∨ z = true →
      nae (three x y (aux x y)) ∧ nae (three (!(aux x y)) z false) := by
  unfold nae
  cases x <;> cases y <;> cases z <;> decide

theorem clause_elim (x y z t : Bool) :
    nae (three x y t) → nae (three (!t) z false) →
      x = true ∨ y = true ∨ z = true := by
  unfold nae
  cases x <;> cases y <;> cases z <;> cases t <;> decide

/-- One additional Boolean name for each clause. -/
theorem split_iff (f : Formula V C) :
    Sat f ↔ ∃ a : Name V C → Bool, ∀ q, nae (values f a q) := by
  constructor
  · rintro ⟨a,h⟩
    let extended : Name V C → Bool
      | .inl v => a v
      | .inr c => aux (evalLit a (f c left)) (evalLit a (f c mid))
    refine ⟨extended, ?_⟩
    rintro ⟨c,j⟩
    have e := clause_intro _ _ _ (h c)
    cases j
    · exact e.1
    · exact e.2
  · rintro ⟨a,h⟩
    exact ⟨fun v => a (.inl v), fun c => clause_elim _ _ _ (a (.inr c))
      (h (c,false)) (h (c,true))⟩

-- The palette, signed names and vertices of the two test triangles per clause.
abbrev Vertex (V C : Type) := Pos ⊕ ((Name V C × Bool) ⊕ (Test C × Pos))
abbrev Edge (V C : Type) := Pos ⊕ ((Name V C × Pos) ⊕ ((Test C × Pos) × Bool))

-- Give the expanded sum types direct instances for downstream finite scans.
instance vertexEq [DecidableEq V] [DecidableEq C] : DecidableEq (Vertex V C) :=
  instDecidableEqSum

instance edgeEq [DecidableEq V] [DecidableEq C] : DecidableEq (Edge V C) :=
  instDecidableEqSum

def palette (i : Pos) : Vertex V C := .inl i
def lit (n : Name V C) (j : Bool) : Vertex V C := .inr (.inl (n,j))
def corner (q : Test C) (i : Pos) : Vertex V C := .inr (.inr (q,i))
def pair (n : Name V C) := three (lit n false) (lit n true) (palette right)

def input (f : Formula V C) (q : Test C) : Pos → Vertex V C :=
  let v i := lit (.inl (f q.1 i).1) (f q.1 i).2
  if q.2 then three (lit (.inr q.1) true) (v right) (palette mid)
  else three (v left) (v mid) (lit (.inr q.1) false)

def side (v : Pos → α) (i : Pos) (b : Bool) := if b then v (next i) else v i

/-- The palette and the signed names give triangles. For each test,
false selects a triangle edge and true an edge to its literal. -/
def graph (f : Formula V C) : Edge V C → Bool → Vertex V C
  | .inl i => side palette i
  | .inr (.inl (n,i)) => side (pair n) i
  | .inr (.inr ((q,i),false)) => side (corner q) i
  | .inr (.inr ((q,i),true)) => fun b => if b then input f q i else corner q i

def triangleOK (t : Pos → Colour) := t left ≠ t mid ∧ t mid ≠ t right ∧ t right ≠ t left

theorem allSides (p : α → Colour) (v : Pos → α) :
    (∀ i, p (side v i false) ≠ p (side v i true)) ↔ triangleOK (p ∘ v) := by
  constructor
  · intro h
    exact ⟨h left,h mid,h right⟩
  · rintro ⟨l,m,r⟩ i
    cases i
    · exact l
    · exact m
    · exact r

structure Proper (f : Formula V C) (p : Vertex V C → Colour) : Prop where
  names : triangleOK (p ∘ palette)
  signs : ∀ n, triangleOK (p ∘ pair n)
  tris : ∀ q, triangleOK (p ∘ corner q)
  avoid : ∀ q i, p (corner q i) ≠ p (input f q i)

theorem graph_iff_proper (f : Formula V C) : Colourable (graph f) ↔ ∃ p, Proper f p := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,(allSides _ _).mp (fun i => h (.inl i)),
      fun n => (allSides _ _).mp (fun i => h (.inr (.inl (n,i)))),
      fun q => (allSides _ _).mp (fun i => h (.inr (.inr ((q,i),false)))),
      fun q i => h (.inr (.inr ((q,i),true)))⟩
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    rintro (i | (⟨n,i⟩ | ⟨⟨q,i⟩,j⟩))
    · exact (allSides _ _).mpr h.names i
    · exact (allSides _ _).mpr (h.signs n) i
    · cases j
      · exact (allSides _ _).mpr (h.tris q) i
      · exact h.avoid q i


theorem exhaust (t : Pos → Colour) (h : triangleOK t) (k : Colour) :
    k = t left ∨ k = t mid ∨ k = t right := by
  have full (u v w z : Colour) :
      u ≠ v → v ≠ w → w ≠ u → z = u ∨ z = v ∨ z = w := by
    cases u <;> cases v <;> cases w <;> cases z <;> decide
  exact full _ _ _ _ h.1 h.2.1 h.2.2

def truth (p : Vertex V C → Colour) (b : Bool) :=
  if b then p (palette left) else p (palette mid)

def decode (p : Vertex V C → Colour) (n : Name V C) :=
  decide (p (lit n false) = p (palette left))

theorem Proper.complement {f : Formula V C} {p : Vertex V C → Colour}
    (h : Proper f p) (n : Name V C) (b : Bool) :
    p (lit n b) = truth p (decode p n ^^ b) := by
  have two (x : Colour) (ne : x ≠ p (palette right)) :
      x = p (palette left) ∨ x = p (palette mid) :=
    (exhaust _ h.names x).elim Or.inl (fun u => Or.inr (u.resolve_right ne))
  have neq : p (lit n false) ≠ p (lit n true) := (h.signs n).1
  have d := two (p (lit n false)) (Ne.symm (h.signs n).2.2)
  have e := two (p (lit n true)) (h.signs n).2.1
  have diff : p (palette left) ≠ p (palette mid) := h.names.1
  rcases d with d|d <;> rcases e with e|e
  · exact False.elim (neq (d.trans e.symm))
  · cases b <;> simp [truth, decode, d, e]
  · cases b <;> simp [truth, decode, d, e, Ne.symm diff]
  · exact False.elim (neq (d.trans e.symm))

theorem Proper.inputs {f : Formula V C} {p : Vertex V C → Colour}
    (h : Proper f p) (q : Test C) (i : Pos) :
    p (input f q i) = truth p (values f (decode p) q i) := by
  obtain ⟨c,j⟩ := q
  cases j <;> cases i <;> try first | exact h.complement _ _ | rfl
  change p (lit (.inr c) false) = truth p (decode p (.inr c))
  simpa only [Bool.xor_false] using h.complement (.inr c) false

theorem Proper.tests {f : Formula V C} {p : Vertex V C → Colour}
    (h : Proper f p) (q : Test C) : nae (values f (decode p) q) := by
  rintro ⟨e₁,e₂⟩
  have avoid (i : Pos) := h.avoid q i
  simp only [h.inputs] at avoid
  rcases exhaust _ (h.tris q) (truth p (values f (decode p) q right)) with a|a|a
  · exact avoid left (by simp only [e₁, e₂]; exact a.symm)
  · exact avoid mid (by simp only [e₂]; exact a.symm)
  · exact avoid right a.symm

def bit (b : Bool) := if b then red else blue

/-- Choose opposite colours at two positions with different inputs. -/
def fill (a : Pos → Bool) : Pos → Colour :=
  if a left = a mid then three (bit (!a left)) yellow (bit (!a right))
  else three (bit (!a left)) (bit (!a mid)) yellow

theorem fill_ok (a : Pos → Bool) (h : nae a) :
    triangleOK (fill a) ∧ ∀ i, fill a i ≠ bit (a i) := by
  cases l : a left <;> cases m : a mid <;> cases r : a right <;>
    simp [nae, l, m, r] at h
  all_goals
    constructor
    · simp [triangleOK, fill, three, bit, l, m, r]
    · intro i
      cases i <;> simp [fill, three, bit, l, m, r]

def paint (f : Formula V C) (a : Name V C → Bool) : Vertex V C → Colour
  | .inl i => three red blue yellow i
  | .inr (.inl (n,b)) => bit (a n ^^ b)
  | .inr (.inr (q,i)) => fill (values f a q) i

theorem paint_input (f : Formula V C) (a : Name V C → Bool) (q : Test C) (i : Pos) :
    paint f a (input f q i) = bit (values f a q i) := by
  obtain ⟨c,j⟩ := q
  cases j <;> cases i <;> try rfl
  simp [input, three, lit, paint, values]

theorem paint_ok (f : Formula V C) (a : Name V C → Bool) (h : ∀ q, nae (values f a q)) :
    Proper f (paint f a) := by
  constructor
  · simp [triangleOK, palette, paint, three]
  · intro n
    cases e : a n <;> simp [triangleOK, pair, three, palette, lit, paint, bit, e]
  · intro q
    exact (fill_ok _ (h q)).1
  · intro q i
    rw [paint_input]
    exact (fill_ok _ (h q)).2 i

theorem sat_iff_colourable (f : Formula V C) : Sat f ↔ Colourable (graph f) := by
  rw [split_iff, graph_iff_proper]
  exact ⟨fun ⟨a,h⟩ => ⟨_,paint_ok f a h⟩, fun ⟨p,h⟩ => ⟨_,h.tests⟩⟩

def combine (a : Lift.Cover α) (b : Lift.Cover β) : Lift.Cover (α ⊕ β) where
  xs := a.xs.map Sum.inl ++ b.xs.map Sum.inr
  nodup := by
    refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
    · exact List.Pairwise.map _ (fun _ _ h e => h (Sum.inl.inj e)) a.nodup
    · exact List.Pairwise.map _ (fun _ _ h e => h (Sum.inr.inj e)) b.nodup
    · intro i hi j hj eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
      contradiction
  all x := by
    cases x <;> simp [a.all,b.all]

theorem combine_length (a : Lift.Cover α) (b : Lift.Cover β) :
    (combine a b).xs.length = a.xs.length + b.xs.length := by simp [combine]

def positions : Lift.Cover Pos :=
  ⟨[left,mid,right],by decide,by intro i; cases i <;> simp⟩

variable (vars : Lift.Cover V) (clauses : Lift.Cover C)

def vertices : Lift.Cover (Vertex V C) :=
  combine positions (combine (cross (combine vars clauses) bits)
    (cross (cross clauses bits) positions))

def edges : Lift.Cover (Edge V C) :=
  combine positions (combine (cross (combine vars clauses) positions)
    (cross (cross (cross clauses bits) positions) bits))

theorem vertex_count :
    (vertices vars clauses).xs.length = 3 + 2 * vars.xs.length + 8 * clauses.xs.length := by
  simp only [vertices, combine_length, cross_length, positions, bits, List.length_cons,
    List.length_nil]
  omega

theorem edge_count :
    (edges vars clauses).xs.length = 3 + 3 * vars.xs.length + 15 * clauses.xs.length := by
  simp only [edges, combine_length, cross_length, positions, bits, List.length_cons,
    List.length_nil]
  omega

/-- Compose with the graph construction, retaining the numerical size bound. -/
theorem partition_iff_sat (f : Formula V C) :
    ∃ (s : Port (Edge V C) → Bool) (H J : Lift.Perm (Site s)) (part : Site s → Nat),
      let m := (siteCover (edges vars clauses) s).xs.length
      1 < m ∧ m ≤ 408 * (3 + 3 * vars.xs.length + 15 * clauses.xs.length) + 8 ∧
      Lift.Full H.f ∧ Lift.Full (fun i => H.f (J.f i)) ∧ (∀ i, part i < m) ∧
      (Sat f ↔ ∃ x : Lift.Perm (Site s),
        (∀ i, part (x.f i) = part i) ∧ ∀ i, J.f i = x.f (x.f (H.f (x.f i)))) := by
  obtain ⟨s,h,j,k,fh,fhj,b,e⟩ := partition_iff (graph f) (edges vars clauses)
  have size := degree_le (edges vars clauses) s
  rw [edge_count] at size
  exact ⟨s,h,j,k,degree_gt _ _,size,fh,fhj,b,(sat_iff_colourable f).trans e⟩

#print axioms sat_iff_colourable
#print axioms vertex_count
#print axioms edge_count
#print axioms partition_iff_sat

end GraphSAT
