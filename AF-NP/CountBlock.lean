import CountBase
import TileTime

/-!
Preserving the count through local tests. The synthesis of a fixed truth
table uses deterministic blocks, so a valid grid assignment determines
all the internal wires, even in the unselected branches of a test.
-/
namespace Count
open TreeTime
variable {A : Type}

/-- Every gate uses a value forced by the external input. -/
def UniqueWires (p : Block A) : Prop :=
  ∀ s (t u : p.I → Bool),
    (∀ i, (p.gate i).Holds (Block.read s t)) →
    (∀ i, (p.gate i).Holds (Block.read s u)) → t = u

def Good (p : Block A) (f : (A → Bool) → Prop) : Prop :=
  (∀ s, p.Produces s true ↔ f s) ∧ UniqueWires p

namespace Synthesis
open Block

private theorem both_unique (p q : Block A) (hp : UniqueWires p) (hq : UniqueWires q) :
    UniqueWires (p.both q) := by
  intro s t u ht hu
  have parts (w : PairId p q → Bool)
      (hw : ∀ i, ((p.both q).gate i).Holds (read s w)) :
      (∀ i, (p.gate i).Holds (read s (fun j => w (.inr (.inl j))))) ∧
      (∀ i, (q.gate i).Holds (read s (fun j => w (.inr (.inr j))))) ∧
      w (.inl ()) = !((read s (fun j => w (.inr (.inl j))) p.out) &&
                      (read s (fun j => w (.inr (.inr j))) q.out)) := by
    rw [← left_read p q s w, ← right_read p q s w]
    exact ⟨fun i => (relocate_iff _ _ _).mp (hw (.inr (.inl i))),
      fun i => (relocate_iff _ _ _).mp (hw (.inr (.inr i))), hw (.inl ())⟩
  obtain ⟨pt,qt,ot⟩ := parts t ht
  obtain ⟨pu,qu,ou⟩ := parts u hu
  have l := hp s _ _ pt pu
  have r := hq s _ _ qt qu
  funext i
  rcases i with (⟨⟩ | i | i)
  · rw [l,r] at ot
    exact ot.trans ou.symm
  · exact congrFun l i
  · exact congrFun r i

private def Computes (f : (A → Bool) → Bool) : Prop :=
  ∃ p : Block A, (∀ s b, p.Produces s b ↔ b = f s) ∧ UniqueWires p

private theorem variableBit (i : A) : Computes (fun s => s i) := by
  refine ⟨Block.input i, fun s _ => ?_, ?_⟩
  · exact ⟨fun ⟨_,_,e⟩ => e.symm,fun e => ⟨fun _ => false,fun _ => rfl,e.symm⟩⟩
  · intro s t u ht hu
    funext j
    exact Eq.trans (ht j) (Eq.symm (hu j))

private theorem constantBit (b : Bool) : Computes (fun _ : A → Bool => b) := by
  refine ⟨Block.fixed b, fun s _ => ?_, ?_⟩
  · exact ⟨fun ⟨_,h,e⟩ => e.symm.trans (h ()),fun e => ⟨fun _ => b,fun _ => rfl,e.symm⟩⟩
  · intro s t u ht hu
    funext j
    exact Eq.trans (ht j) (Eq.symm (hu j))

private theorem nand {f g : (A → Bool) → Bool} (h : Computes f) (k : Computes g) :
    Computes (fun s => !(f s && g s)) := by
  obtain ⟨p,hp,up⟩ := h
  obtain ⟨q,hq,uq⟩ := k
  exact ⟨p.both q,fun s b => by simp [both_iff,hp,hq],both_unique p q up uq⟩

private theorem branch (i : A) {f g : (A → Bool) → Bool} (h : Computes f) (k : Computes g) :
    Computes (fun s => if s i then f s else g s) := by
  have e : (fun s => if s i then f s else g s) =
      fun s => !(!(s i && f s) && !(!(s i && s i) && g s)) := by
    funext s
    cases s i <;> cases f s <;> cases g s <;> rfl
  rw [e]
  have v := variableBit i
  exact nand (nand v h) (nand (nand v v) k)

private theorem build (l : List A) (f : (A → Bool) → Bool)
    (agree : ∀ s t, (∀ i ∈ l, s i = t i) → f s = f t) : Computes f := by
  classical
  induction l generalizing f with
  | nil =>
    have e : f = (fun _ => f (fun _ => false)) :=
      funext fun s => agree _ _ (by simp)
    rw [e]
    exact constantBit _
  | cons i l ih =>
    let g (b : Bool) (s : A → Bool) := f (fun j => if i = j then b else s j)
    have sub (b : Bool) : Computes (g b) := by
      apply ih
      intro s t same
      apply agree
      intro j hj
      rcases List.mem_cons.mp hj with rfl | mem
      · simp
      · simp [same j mem]
    have e : f = (fun s => if s i then g true s else g false s) := by
      funext s
      have self : (fun j => if i = j then s i else s j) = s := by
        funext j
        split <;> simp_all
      have hx : f s = g (s i) s := congrArg f self.symm
      cases h : s i <;> simp [h] at hx <;> exact hx
    rw [e]
    exact branch i (sub true) (sub false)

end Synthesis

theorem synth (l : List A) (all : ∀ i, i ∈ l) (f : (A → Bool) → Prop) :
    ∃ p : Block A, Good p f := by
  classical
  obtain ⟨p,h,u⟩ := Synthesis.build l (fun s => decide (f s))
    (fun s t same => by rw [show s = t from funext (fun i => same i (all i))])
  refine ⟨p,fun s => ?_,u⟩
  rw [h]
  simp

def LocalSol (g : Grid A) (f : (A → Bool) → Prop) :=
  {s : g.V → Bool // ∀ i, f (Block.read s id ∘ g.arg i)}

namespace Synthesis
variable (g : Grid A) (p : Block A)

private def table (s : g.V → Bool) (t : g.Q → p.I → Bool) : g.W p → Bool :=
  Block.read (Block.read s id) (fun k => t k.1 k.2)

private def accepts (s : g.V → Bool) (i : g.Q) (t : p.I → Bool) : Prop :=
  let r := Block.read (Block.read s id ∘ g.arg i) t
  (∀ j, (p.gate j).Holds r) ∧ r p.out = true

private theorem table_iff (s : g.V → Bool) (t : g.Q → p.I → Bool) :
    (g.net p).network.Holds (table g p s t) ↔ ∀ i, accepts g p s i (t i) := by
  have link (i : g.Q) :
      table g p s t ∘ g.link p i = Block.read (Block.read s id ∘ g.arg i) (t i) := by
    funext j
    cases j <;> rfl
  constructor
  · intro h i
    unfold accepts
    rw [← link]
    exact ⟨fun j => (relocate_iff _ _ _).mp (h (.inr (.inl (i,j)))), h (.inr (.inr i))⟩
  · intro h
    rintro (b | ⟨i,j⟩ | i)
    · rfl
    · apply (relocate_iff _ (p.gate j) (table g p s t)).mpr
      rw [link]
      exact (h i).1 j
    · change (table g p s t ∘ g.link p i) p.out = true
      rw [link]
      exact (h i).2

private def external (v : Labellings (g.net p)) (i : g.V) := v.val (.inl (.inl i))

private def internal (v : Labellings (g.net p)) (i : g.Q) (j : p.I) := v.val (.inr (i,j))

private theorem recover (v : Labellings (g.net p)) :
    table g p (external g p v) (internal g p v) = v.val := by
  funext w
  rcases w with (i | b) | k
  · rfl
  · exact Eq.symm (v.property (.inl b))
  · rfl

private theorem valid (v : Labellings (g.net p)) :
    ∀ i, accepts g p (external g p v) i (internal g p v i) := by
  rw [← table_iff, recover]
  exact v.property

end Synthesis
open Synthesis

/-- Constants are pinned, the original inputs are retained, and every site
has its own copy of the unique internal labelling of the accepted block. -/
noncomputable def gridIso (g : Grid A) (p : Block A) (f : (A → Bool) → Prop) (h : Good p f) :
    Iso (LocalSol g f) (Labellings (g.net p)) := by
  let t (x : LocalSol g f) (i : g.Q) := Classical.choose ((h.1 _).mpr (x.property i))
  have ht (x : LocalSol g f) (i : g.Q) : accepts g p x.val i (t x i) :=
    Classical.choose_spec ((h.1 _).mpr (x.property i))
  let project (v : Labellings (g.net p)) : LocalSol g f :=
    ⟨external g p v,fun i => (h.1 _).mp ⟨internal g p v i,valid g p v i⟩⟩
  refine ⟨fun x => ⟨table g p x.val (t x), (table_iff g p _ _).mpr (ht x)⟩,
    project,fun _ => Subtype.ext rfl,?_⟩
  intro v
  have e : t (project v) = internal g p v := by
    funext i
    exact h.2 _ _ _ (ht (project v) i).1 (valid g p v i).1
  apply Subtype.ext
  change table g p (external g p v) (t (project v)) = v.val
  rw [e,recover]

#print axioms synth
#print axioms gridIso

end Count
