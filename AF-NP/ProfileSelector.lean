import ProfileRealization

/-! A selector for two arbitrary Boolean networks. It checks every
active constraint, including pins, and sets every inactive wire to
false. One fixed NAND block implements all the conditional rows. -/
namespace Count.Profile
open TreeTime CircuitSAT

namespace Selector

inductive Port where
  | control | desired | x | y | z
open Port

def test (v : Port → Bool) : Prop :=
  v control = v desired → v z = !(v x && v y)

private theorem block_exists : ∃ p : Block Port, Good p test :=
  synth [control,desired,x,y,z] (by intro i; cases i <;> simp) test

noncomputable def block : Block Port := Classical.choose block_exists

theorem ok : Good block test := Classical.choose_spec block_exists

private def single : Lift.Cover Unit := ⟨[()],by simp,by intro i; simp⟩

private def gated {W V : Type} (i : W) (f : V → W) (side : Bool)
    (g : Gate V) : Port → W ⊕ Bool
  | .control => .inl i
  | desired => .inr side
  | x => match g with
    | .nand a _ _ => .inl (f a)
    | .pin _ b => .inr (!b)
  | y => match g with
    | .nand _ b _ => .inl (f b)
    | .pin _ _ => .inr true
  | z => match g with
    | .nand _ _ c => .inl (f c)
    | .pin c _ => .inl (f c)

private theorem gated_iff {W V : Type} (i : W) (f : V → W) (side : Bool)
    (g : Gate V) (s : W → Bool) :
    test (Block.read s id ∘ gated i f side g) ↔
      (s i = side → g.Holds (s ∘ f)) := by
  cases g with
  | nand => rfl
  | pin _ b => cases b <;> rfl

private def rows {W : Type} (a : Net) (i : W) (f : a.V → W) (side : Bool) :
    a.V ⊕ a.G → Port → W ⊕ Bool
  | .inl v => gated i f (!side) (.pin v false)
  | .inr g => gated i f side (a.network.gate g)

private theorem rows_iff {W : Type} (a : Net) (i : W) (f : a.V → W)
    (side : Bool) (s : W → Bool) :
    (∀ r, test (Block.read s id ∘ rows a i f side r)) ↔
    (s i = side → a.network.Holds (s ∘ f)) ∧ (s i = !side → ∀ v, s (f v) = false) := by
  constructor
  · intro h
    exact ⟨fun h₀ g => (gated_iff _ _ _ (a.network.gate g) _).mp (h (.inr g)) h₀,
      fun h₀ v => (gated_iff _ _ _ (.pin v false) _).mp (h (.inl v)) h₀⟩
  · rintro ⟨on,off⟩ (v | g)
    · exact (gated_iff _ _ _ (.pin v false) _).mpr (fun e => off e v)
    · exact (gated_iff _ _ _ (a.network.gate g) _).mpr (fun e => on e g)

variable (a b : Net)

abbrev W := Unit ⊕ a.V ⊕ b.V

def left (v : a.V) : W a b := .inr (.inl v)
def right (v : b.V) : W a b := .inr (.inr v)

def grid : Grid Port where
  V := W a b
  Q := (a.V ⊕ a.G) ⊕ (b.V ⊕ b.G)
  v := Key.unit.sum (a.wkey.sum b.wkey)
  q := (a.wkey.sum a.gkey).sum (b.wkey.sum b.gkey)
  vs := GraphSAT.combine single (GraphSAT.combine a.wires b.wires)
  qs := GraphSAT.combine (GraphSAT.combine a.wires a.gates) (GraphSAT.combine b.wires b.gates)
  arg := Sum.elim (rows a (.inl ()) (left a b) false) (rows b (.inl ()) (right a b) true)

private theorem valid (s : W a b → Bool) :
    (∀ i, test (Block.read s id ∘ (grid a b).arg i)) ↔
      (s (.inl ()) = false → a.network.Holds (s ∘ left a b) ∧ ∀ v, s (right a b v) = false) ∧
      (s (.inl ()) = true → b.network.Holds (s ∘ right a b) ∧ ∀ v, s (left a b v) = false) := by
  have ha := rows_iff a (.inl ()) (left a b) false s
  have hb := rows_iff b (.inl ()) (right a b) true s
  constructor
  · intro h
    have u := ha.mp (fun i => h (.inl i))
    have v := hb.mp (fun i => h (.inr i))
    exact ⟨fun e => ⟨u.1 e,v.2 e⟩,fun e => ⟨v.1 e,u.2 e⟩⟩
  · rintro ⟨u,v⟩ (i | i)
    · exact ha.mpr ⟨fun e => (u e).1,fun e => (v e).2⟩ i
    · exact hb.mpr ⟨fun e => (v e).1,fun e => (u e).2⟩ i

private def put : Labellings a ⊕ Labellings b → W a b → Bool
  | .inl _, .inl () => false
  | .inr _, .inl () => true
  | .inl t, .inr (.inl i) => t.val i
  | .inr t, .inr (.inr i) => t.val i
  | _, _ => false

private def place (t : Labellings a ⊕ Labellings b) : LocalSol (grid a b) test :=
  ⟨put a b t,by
    apply (valid a b _).mpr
    cases t with
    | inl t => exact ⟨fun _ => ⟨t.property,fun _ => rfl⟩,fun e => Bool.noConfusion e⟩
    | inr t => exact ⟨fun e => Bool.noConfusion e,fun _ => ⟨t.property,fun _ => rfl⟩⟩⟩

private theorem place_bij : Function.Injective (place a b) ∧ Function.Surjective (place a b) := by
  constructor
  · rintro (t | t) (u | u) e
    · exact congrArg Sum.inl (Subtype.ext (funext fun i =>
        congrArg (fun s => s.val (left a b i)) e))
    · exact Bool.noConfusion (show false = true from congrArg (fun s => s.val (.inl ())) e)
    · exact Bool.noConfusion (show true = false from congrArg (fun s => s.val (.inl ())) e)
    · exact congrArg Sum.inr (Subtype.ext (funext fun i =>
        congrArg (fun s => s.val (right a b i)) e))
  · intro s
    have h := (valid a b _).mp s.property
    cases e : s.val (.inl ()) with
    | false =>
      refine ⟨.inl ⟨_,(h.1 e).1⟩,Subtype.ext (funext ?_)⟩
      rintro (_ | v | w)
      · exact e.symm
      · rfl
      · exact ((h.1 e).2 w).symm
    | true =>
      refine ⟨.inr ⟨_,(h.2 e).1⟩,Subtype.ext (funext ?_)⟩
      rintro (_ | v | w)
      · exact e.symm
      · exact ((h.2 e).2 v).symm
      · rfl

noncomputable def net : Net := (grid a b).net block

noncomputable def mark : (net a b).V := .inl (.inl (.inl ()))

noncomputable def splitIso : Iso (Labellings a ⊕ Labellings b) (Labellings (net a b)) :=
  (Iso.ofBijective (place a b) (place_bij a b)).trans (gridIso (grid a b) block test ok)

theorem off (s : Labellings a) :
    ((splitIso a b).toFun (.inl s)).val (mark a b) = false := rfl
theorem on (s : Labellings b) :
    ((splitIso a b).toFun (.inr s)).val (mark a b) = true := rfl

/-- Separate resources for the original wires and constraints. The block
size is constant across all input networks. -/
def rowsCount := a.wires.xs.length + a.gates.xs.length + (b.wires.xs.length + b.gates.xs.length)

theorem dimensions :
    (net a b).wires.xs.length =
      1 + (a.wires.xs.length + b.wires.xs.length) + 2 + rowsCount a b * block.ids.xs.length ∧
    (net a b).gates.xs.length =
      2 + (rowsCount a b * block.ids.xs.length + rowsCount a b) := by
  simp only [net,Grid.net,grid,GraphSAT.combine_length,GraphSlots.cross_length,rowsCount]
  exact ⟨rfl,rfl⟩

private abbrev Scored (j : Nat) :=
  {s : Labellings (net a b) // ones (net a b) [mark a b] s.val = j}

private theorem zero : Size (Scored a b 0) (card (Labellings a)) := by
  apply (size_net a).congr
  apply Iso.ofBijective (fun s => ⟨(splitIso a b).toFun (.inl s), rfl⟩)
  constructor
  · intro s t e
    exact Sum.inl.inj ((splitIso a b).inj (congrArg Subtype.val e))
  · rintro ⟨s,h⟩
    obtain ⟨t | t,rfl⟩ := (splitIso a b).surj s
    · exact ⟨t,rfl⟩
    · exact False.elim (Nat.noConfusion (show 1 = 0 from h))

private theorem one : Size (Scored a b 1) (card (Labellings b)) := by
  apply (size_net b).congr
  apply Iso.ofBijective (fun s => ⟨(splitIso a b).toFun (.inr s), rfl⟩)
  constructor
  · intro s t e
    exact Sum.inr.inj ((splitIso a b).inj (congrArg Subtype.val e))
  · rintro ⟨s,h⟩
    obtain ⟨t | t,rfl⟩ := (splitIso a b).surj s
    · exact False.elim (Nat.noConfusion (show 0 = 1 from h))
    · exact ⟨t,rfl⟩

private theorem high (j : Nat) : Size (Scored a b (j+2)) 0 := by
  have none (s : Scored a b (j+2)) : False := by
    have le : ones (net a b) [mark a b] s.val.val ≤ 1 := List.length_filter_le _ _
    rw [s.property] at le
    omega
  exact ⟨⟨[],by simp,fun s => (none s).elim⟩,rfl⟩

theorem histogram (j : Nat) :
    counts (net a b) [mark a b] j =
      ([card (Labellings a), card (Labellings b)][j]?).getD 0 := by
  cases j with
  | zero => exact (zero a b).eq
  | succ j =>
    cases j with
    | zero => exact (one a b).eq
    | succ j => exact (high a b j).eq

theorem total : card (Labellings (net a b)) = card (Labellings a) + card (Labellings b) := by
  have sz : Size (Labellings a ⊕ Labellings b) (card (Labellings a) + card (Labellings b)) := by
    obtain ⟨l,e⟩ := size_net a
    obtain ⟨r,f⟩ := size_net b
    exact ⟨GraphSAT.combine l r,by rw [GraphSAT.combine_length,e,f]⟩
  exact (sz.congr (splitIso a b)).eq

def unit : Net :=
  ⟨Unit,Unit,single,single,Key.unit,Key.unit,⟨fun _ => .pin () false⟩⟩

theorem unit_card : card (Labellings unit) = 1 := by
  let s : Labellings unit := ⟨fun _ => false, fun _ => rfl⟩
  apply Size.eq
  refine ⟨⟨[s],by simp,fun v => List.mem_singleton.mpr (Subtype.ext (funext ?_))⟩,rfl⟩
  intro i
  cases i
  exact v.property ()

def impossible : Net :=
  ⟨Unit,Bool,single,GraphSlots.bits,Key.unit,Key.bits,⟨fun b => .pin () b⟩⟩

private theorem impossible_card : card (Labellings impossible) = 0 := by
  have none (v : Labellings impossible) : False := by
    have e : v.val () = false := v.property false
    have f : v.val () = true := v.property true
    exact Bool.noConfusion (e.symm.trans f)
  exact Size.eq ⟨⟨[],by simp,fun v => (none v).elim⟩,rfl⟩

/-- For a fixed integer weight, repeat the selector a fixed number
of times. This takes the weight in unary and never enumerates the
assignments of a network. -/
noncomputable def copies : Nat → Net
  | 0 => impossible
  | k+1 => net (copies k) a

theorem copies_card (k : Nat) :
    card (Labellings (copies a k)) = k * card (Labellings a) := by
  induction k with
  | zero => rw [copies,impossible_card,Nat.zero_mul]
  | succ k ih => rw [copies,total,ih,Nat.succ_mul]

end Selector

theorem selector (a b : Net) :
    ∃ (d : Net) (i : d.V), ∀ j, counts d [i] j =
      ([card (Labellings a), card (Labellings b)][j]?).getD 0 :=
  ⟨Selector.net a b,Selector.mark a b,Selector.histogram a b⟩

theorem selector_plus_one (a b : Net) :
    ∃ (d : Net) (i : d.V), ∀ j, counts d [i] j =
      ([card (Labellings a)+1, card (Labellings b)+1][j]?).getD 0 := by
  obtain ⟨d,i,h⟩ := selector (Selector.net a Selector.unit) (Selector.net b Selector.unit)
  exact ⟨d,i,fun j => by rw [h,Selector.total,Selector.total,Selector.unit_card]⟩

theorem selector_weighted (a b : Net) (u v : Nat) :
    ∃ (d : Net) (i : d.V), ∀ j, counts d [i] j =
      ([u * card (Labellings a), v * card (Labellings b)][j]?).getD 0 := by
  obtain ⟨d,i,h⟩ := selector (Selector.copies a u) (Selector.copies b v)
  exact ⟨d,i,fun j => by rw [h,Selector.copies_card,Selector.copies_card]⟩

theorem selector_weighted_plus_one (a b : Net) (u v : Nat) :
    ∃ (d : Net) (i : d.V), ∀ j, counts d [i] j =
      ([u * (card (Labellings a)+1), v * (card (Labellings b)+1)][j]?).getD 0 := by
  obtain ⟨d,i,h⟩ := selector_weighted
    (Selector.net a Selector.unit) (Selector.net b Selector.unit) u v
  exact ⟨d,i,fun j => by rw [h,Selector.total,Selector.total,Selector.unit_card]⟩

#print axioms selector_weighted
#print axioms selector_weighted_plus_one
#print axioms Selector.dimensions
#print axioms Selector.splitIso
#print axioms selector
#print axioms selector_plus_one
end Count.Profile
