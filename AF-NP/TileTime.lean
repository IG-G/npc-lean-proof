import LocalNand

/-! Uniform repetition of a fixed test. Each site reads some named
bits or Boolean constants. Only the bit and site lists and the incidence
maps depend on the input. -/
namespace TreeTime
open CircuitSAT
variable {A : Type}

structure Grid (A : Type) where
  V : Type
  Q : Type
  v : Key V
  q : Key Q
  vs : Lift.Cover V
  qs : Lift.Cover Q
  arg : Q → A → V ⊕ Bool

namespace Grid
variable (a : Grid A) (p : Block A)

def Sat (f : (A → Bool) → Prop) :=
  ∃ s : a.V → Bool, ∀ i, f (Block.read s id ∘ a.arg i)

abbrev W := (a.V ⊕ Bool) ⊕ (a.Q × p.I)
abbrev G := Bool ⊕ ((a.Q × p.I) ⊕ a.Q)

def link (i : a.Q) : (A ⊕ p.I) → a.W p
  | .inl j => .inl (a.arg i j)
  | .inr j => .inr (i,j)

def rule : a.G p → Gate (a.W p)
  | .inl b => .pin (.inl (.inr b)) b
  | .inr (.inl (i,j)) => relocate (a.link p i) (p.gate j)
  | .inr (.inr i) => .pin (a.link p i p.out) true

def net : Net where
  V := a.W p
  G := a.G p
  wires := GraphSAT.combine (GraphSAT.combine a.vs GraphSlots.bits)
    (GraphSlots.cross a.qs p.ids)
  gates := GraphSAT.combine GraphSlots.bits
    (GraphSAT.combine (GraphSlots.cross a.qs p.ids) a.qs)
  wkey := (a.v.sum Key.bits).sum (a.q.prod p.key)
  gkey := Key.bits.sum ((a.q.prod p.key).sum a.q)
  network := ⟨a.rule p⟩

private theorem read_link (s : a.V → Bool) (t : a.Q × p.I → Bool) (i : a.Q) :
    Block.read (Block.read s id) t ∘ a.link p i =
      Block.read (Block.read s id ∘ a.arg i) (fun j => t (i,j)) := by
  funext j; cases j <;> rfl

theorem correct (f : (A → Bool) → Prop)
    (good : ∀ s, p.Produces s true ↔ f s) :
    a.Sat f ↔ (a.net p).network.Sat := by
  change _ ↔ ∃ v : a.W p → Bool, ∀ g, (a.rule p g).Holds v
  constructor
  · rintro ⟨s,h⟩
    let t (i : a.Q) := Classical.choose ((good _).mpr (h i))
    have ht (i : a.Q) := Classical.choose_spec ((good _).mpr (h i))
    let vals := Block.read (Block.read s id) (fun k : a.Q × p.I => t k.1 k.2)
    refine ⟨vals,?_⟩
    rintro (b | ⟨i,j⟩ | i)
    · rfl
    · apply (relocate_iff _ (p.gate j) vals).mpr
      unfold vals
      rw [read_link]
      exact (ht i).1 j
    · change (vals ∘ a.link p i) p.out = true
      unfold vals
      rw [read_link]
      exact (ht i).2
  · rintro ⟨v,h⟩
    let s (i : a.V) := v (.inl (.inl i))
    let t (k : a.Q × p.I) := v (.inr k)
    have val : v = Block.read (Block.read s id) t := by
      funext w
      rcases w with (i | b) | k
      · rfl
      · exact h (.inl b)
      · rfl
    refine ⟨s,fun i => (good _).mp ⟨fun j => t (i,j),?_,?_⟩⟩
    · intro j
      have g := (relocate_iff (a.link p i) (p.gate j) v).mp (h (.inr (.inl (i,j))))
      rw [val,read_link] at g
      exact g
    · have g : (v ∘ a.link p i) p.out = true := h (.inr (.inr i))
      rw [val,read_link] at g
      exact g

variable {X : Type} {e : X → D}

structure Uniform (e : X → D) (a : X → Grid A) : Prop where
  vars : P e (fun x => (a x).v.pack (a x).vs.xs)
  sites : P e (fun x => (a x).q.pack (a x).qs.xs)
  read : ∀ {Y : Type} (r : Y → X) (u : Y → D) (i : ∀ y, (a (r y)).Q),
    P u (fun y => e (r y)) → P u (fun y => (a (r y)).q (i y)) →
    ∀ j : A, P u (fun y => ((a (r y)).v.sum Key.bits) ((a (r y)).arg (i y) j))

private theorem fixedTable {B : Type} (key : Key B) (cover : Lift.Cover B)
    (f : X → B → D) (i : X → B) (h : P e (fun x => key (i x)))
    (rows : ∀ j, P e (fun x => f x j)) : P e (fun x => f x (i x)) := by
  refine P.lookup (fun _ => key) (fun _ => cover) f i ?_ h
  have tab (l : List B) : P e (fun x => key.tab l (f x)) := by
    induction l with
    | nil => exact P.const e .nil
    | cons j l ih => exact ((P.const e (key j)).pair (rows j)).pair ih
  exact tab cover.xs

theorem emit (a : X → Grid A) (h : Uniform e a) :
    P e (fun x => ((a x).net p).code) := by
  let k (x) := (a x).q.prod p.key
  let cells (x) := GraphSlots.cross (a x).qs p.ids
  have grid := P.cross (fun x => (a x).q) (fun _ => p.key) (fun x => (a x).qs)
    (fun _ => p.ids) h.sites (P.const e (p.key.pack p.ids.xs))
  have links {Y : Type} (r : Y → X) (u : Y → D) (i : ∀ y, (a (r y)).Q)
      (hu : P u (fun y => e (r y))) (hi : P u (fun y => (a (r y)).q (i y)))
      (j : A ⊕ p.I) :
      P u (fun y => ((a (r y)).net p).wkey ((a (r y)).link p (i y) j)) := by
    cases j with
    | inl l => exact (h.read r u i hu hi l).tagged false
    | inr l => exact (hi.pair (P.const u (p.key l))).tagged true
  apply P.pair
  · have wires := P.combine (fun x => (a x).v) (fun _ => Key.bits) (fun x => (a x).vs)
      (fun _ => GraphSlots.bits) h.vars (P.const e (Key.bits.pack GraphSlots.bits.xs))
    exact P.combine (fun x => (a x).v.sum Key.bits) k
      (fun x => GraphSAT.combine (a x).vs GraphSlots.bits) cells wires grid
  · let row (x : X) (j : (a x).G p) :=
      D.pair (((a x).net p).gkey j) (((a x).net p).row j)
    apply P.blocks (fun _ => GraphSlots.bits)
      (fun x => GraphSAT.combine (cells x) (a x).qs) row
    · let pin (b : Bool) := D.pair (.pair (.bit false) (.bit b))
        (.pair (.bit false) (.pair (.pair (.bit false) (.pair (.bit true) (.bit b))) (.bit b)))
      exact P.const e (.list [pin false,pin true])
    · apply P.blocks cells (fun x => (a x).qs) (fun x j => row x (.inr j))
      · apply P.map (fun x => (cells x).xs) (fun x => (k x).code) _ grid
        intro Y r u i hu hi
        let q (y) := (i y).1
        let g (y : Y) (j : p.I) :=
          gateCode ((a (r y)).net p).wkey (relocate ((a (r y)).link p (q y)) (p.gate j))
        refine (((hi.tagged false).tagged true).pair
          (fixedTable p.key p.ids g (fun y => (i y).2) hi.snd ?_))
        intro j
        have get := links r u q hu hi.fst
        unfold g
        cases p.gate j with
        | pin l b => exact ((get l).pair (P.const u (.bit b))).tagged false
        | nand l m n => exact (get l).nand (get m) (get n)
      · apply P.map (fun x => (a x).qs.xs) (fun x => (a x).q.code) _ h.sites
        intro Y r u i hu hi
        exact ((hi.tagged true).tagged true).pair
          (((links r u i hu hi p.out).pair (P.const u (.bit true))).tagged false)

/-- All sites use one fixed finite predicate, independent of input size. -/
theorem np (a : X → Grid A) (h : Uniform e a) (l : List A) (all : ∀ j, j ∈ l)
    (f : (A → Bool) → Prop) : NP e (fun x => (a x).Sat f) := by
  classical
  obtain ⟨b,hb⟩ := HasBlock.finite l all (fun s => decide (f s))
  refine ⟨fun x => (a x).net b, emit b a h, fun x => (a x).correct b f ?_⟩
  intro s
  rw [hb]
  simp

#print axioms correct
#print axioms emit
#print axioms np
end Grid
end TreeTime
