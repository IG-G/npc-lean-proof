import TreeMachine

/-! Uniform transformations. The index X is a set of test cases, possibly
infinite. One program must work on every encoded input in that set. -/
namespace TreeTime
variable {X Y : Type}

def P (e o : X → D) := ∃ p : Prog, ∀ x, p.eval (e x) = o x

namespace P
variable {e a b c : X → D} {u : Y → D}

theorem arg (e : X → D) : P e e := ⟨.arg,fun _ => rfl⟩

theorem const (e : X → D) (d : D) : P e (fun _ => d) := by
  induction d with
  | nil => exact ⟨.nil,fun _ => rfl⟩
  | pair a b ha hb =>
    obtain ⟨f,h⟩ := ha
    obtain ⟨g,k⟩ := hb
    exact ⟨.pair f g,fun x => by simp [h,k]⟩

theorem cast (h : P e a) (eq : ∀ x, a x = b x) : P e b :=
  funext eq ▸ h

theorem pull (h : P e a) (r : Y → X) (k : P u (fun y => e (r y))) :
    P u (fun y => a (r y)) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨.comp f g, fun y => by simp [hf,hg]⟩

theorem pair (h : P e a) (k : P e b) : P e (fun x => D.pair (a x) (b x)) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨.pair f g,fun x => by simp [hf,hg]⟩

theorem tag (h : P e a) (t : Bool) : P e (fun x => D.pair (.bit t) (a x)) :=
  (P.const e (.bit t)).pair h

theorem fst (h : P e a) : P e (fun x => (a x).fst) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨.fst f,fun x => by simp [hf]⟩

theorem snd (h : P e a) : P e (fun x => (a x).snd) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨.snd f,fun x => by simp [hf]⟩

theorem eq (h : P e a) (k : P e b) :
    P e (fun x => D.bit (decide (a x = b x))) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨.eq f g, fun x => by simp [hf,hg]⟩

theorem cond {t : X → Bool} (h : P e (fun x => D.bit (t x))) (yes : P e a) (no : P e b) :
    P e (fun x => if t x then a x else b x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨f,hf⟩ := yes
  obtain ⟨g,hg⟩ := no
  exact ⟨.branch p f g, fun x => by cases w : t x <;> simp [hf,hg,hp,w]⟩

theorem cases {t : X → Bool} (h : P e (fun x => D.bit (t x)))
    (yes : P (fun z : {x // t x = true} => e z.val) (fun z => a z.val))
    (no : P (fun z : {x // t x = false} => e z.val) (fun z => a z.val)) : P e a := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨f,hf⟩ := yes
  obtain ⟨g,hg⟩ := no
  refine ⟨.branch p f g, fun x => ?_⟩
  cases w : t x with
  | true => simpa [hp,w] using hf ⟨x,w⟩
  | false => simpa [hp,w] using hg ⟨x,w⟩

theorem boolCases {t : X → Bool} {v : X → Bool → D} (h : P e (fun x => D.bit (t x)))
    (s : ∀ j, P e (fun x => v x j)) : P e (fun x => v x (t x)) :=
  (h.cond (s true) (s false)).cast (fun x => by cases t x <;> rfl)

theorem map {A : X → Type} (l : ∀ x, List (A x)) (enc out : ∀ x, A x → D)
    (h : P e (fun x => D.list ((l x).map (enc x))))
    (body : ∀ {Y : Type} (r : Y → X) (u : Y → D) (i : ∀ y, A (r y)),
      P u (fun y => e (r y)) → P u (fun y => enc (r y) (i y)) →
      P u (fun y => out (r y) (i y))) :
    P e (fun x => D.list ((l x).map (out x))) := by
  let src (z : Sigma A) := D.pair (e z.1) (enc z.1 z.2)
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := body Sigma.fst src Sigma.snd (arg src).fst (arg src).snd
  refine ⟨.map f g, fun x => ?_⟩
  simp only [Prog.eval,hf,D.items_list,List.map_map]
  exact congrArg D.list (congrArg (fun k => (l x).map k) (funext fun i => hg ⟨x,i⟩))

end P

structure Key (A : Type) where
  code : A → D
  inj : Function.Injective code

instance {A : Type} : CoeFun (Key A) (fun _ => A → D) := ⟨Key.code⟩
namespace Key

variable {A B : Type}

def bits : Key Bool := ⟨D.bit,by intro i j; cases i <;> cases j <;> simp⟩
def unit : Key Unit := ⟨fun _ => .nil,fun {_ _} _ => rfl⟩
def prod (a : Key A) (b : Key B) : Key (A × B) where
  code i := .pair (a i.1) (b i.2)
  inj := fun _ _ h => Prod.ext (a.inj (D.pair.inj h).1) (b.inj (D.pair.inj h).2)

def sum (a : Key A) (b : Key B) : Key (A ⊕ B) where
  code
    | .inl i => .pair (.bit false) (a i)
    | .inr i => .pair (.bit true) (b i)
  inj := by
    intro i j e
    cases i <;> cases j <;> simp at e
    · exact congrArg Sum.inl (a.inj e)
    · exact congrArg Sum.inr (b.inj e)

def pack (k : Key A) (l : List A) : D := .list (l.map k.code)
def tab (k : Key A) (l : List A) (f : A → D) : D :=
  .list (l.map (fun i => .pair (k i) (f i)))

end Key
end TreeTime
