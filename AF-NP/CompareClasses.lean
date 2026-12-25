import CountComplete

/-!
Comparison classes on binary words. GapP functions are differences of two
#P functions. Test a gap for zero for C_=P, and for positivity for PP.
All many-one reductions below are deterministic one-tape transducers.
-/
namespace Count.Compare
open TreeTime TapeBridge

abbrev Language := Bits → Prop
abbrev Relation := Nat → Nat → Prop

def GapP (gap : Bits → Int) : Prop :=
  ∃ f g : FunctionOnWords, SharpP f ∧ SharpP g ∧
    ∀ w, gap w = (f w : Int) - (g w : Int)

def CEqP (L : Language) : Prop :=
  ∃ gap, GapP gap ∧ ∀ w, L w ↔ gap w = 0

def PP (L : Language) : Prop :=
  ∃ gap, GapP gap ∧ ∀ w, L w ↔ 0 < gap w

def CompleteFor (classOf : Language → Prop) (K : Language) : Prop :=
  classOf K ∧ ∀ L, classOf L → ∃ r, Writes r ∧ ∀ w, L w ↔ K (r w)

def ByCounts (r : Relation) (L : Language) : Prop :=
  ∃ f g : FunctionOnWords, SharpP f ∧ SharpP g ∧
    ∀ w, L w ↔ r (f w) (g w)

theorem ceqp_counts (L : Language) : CEqP L ↔ ByCounts Eq L := by
  constructor
  · rintro ⟨gap,⟨f,g,hf,hg,eq⟩,ok⟩
    refine ⟨f,g,hf,hg,fun w => ?_⟩
    rw [ok,eq]
    omega
  · rintro ⟨f,g,hf,hg,ok⟩
    refine ⟨fun w => (f w : Int) - (g w : Int),⟨f,g,hf,hg,fun _ => rfl⟩,fun w => ?_⟩
    rw [ok]
    dsimp only
    omega

theorem pp_counts (L : Language) : PP L ↔ ByCounts (· > ·) L := by
  constructor
  · rintro ⟨gap,⟨f,g,hf,hg,eq⟩,ok⟩
    refine ⟨f,g,hf,hg,fun w => ?_⟩
    rw [ok,eq]
    omega
  · rintro ⟨f,g,hf,hg,ok⟩
    refine ⟨fun w => (f w : Int) - (g w : Int),⟨f,g,hf,hg,fun _ => rfl⟩,fun w => ?_⟩
    rw [ok]
    dsimp only
    omega

#print axioms ceqp_counts
#print axioms pp_counts
end Count.Compare
