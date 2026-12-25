import ProfileCost

/-! Composition of the public connections between open paths. A state
is a Boolean assignment on all entrances with its three phases. The
residue of each path is chosen before the labels are known. -/
namespace Count.Profile

structure Route (A : Type) where
  link : Lift.Perm A
  res : A → Fin 3

namespace Route
variable {A B I : Type} {n m : Nat}

abbrev States (r : Route A) (f : A → A) :=
  {u : A → Fin 3 → Bool // ∀ i j, u (r.link.f (f i)) j = u i (j + r.res i)}

def disjoint (r : Route A) (s : Route B) : Route (A ⊕ B) where
  link := ⟨Sum.map r.link.f s.link.f,Sum.map r.link.g s.link.g,
    by rintro (a|b) <;> simp [Lift.Perm.left],
    by rintro (a|b) <;> simp [Lift.Perm.right]⟩
  res := Sum.elim r.res s.res

def disjointIso (r : Route A) (s : Route B) (f : A → A) (g : B → B) :
    Iso ((r.disjoint s).States (Sum.map f g)) (r.States f × s.States g) where
  toFun u := (⟨fun i => u.val (.inl i), fun i => u.property (.inl i)⟩,
              ⟨fun i => u.val (.inr i), fun i => u.property (.inr i)⟩)
  invFun v := ⟨Sum.elim v.1.val v.2.val,by
    rintro (i|i)
    · exact v.1.property i
    · exact v.2.property i⟩
  left u := by apply Subtype.ext; funext i; cases i <;> rfl
  right _ := rfl

theorem join {r : Route A} {s : Route B} {f : A → A} {g : B → B}
    (h : Cost (r.States f) n) (k : Cost (s.States g) m) :
    Cost ((r.disjoint s).States (Sum.map f g)) (n + m) :=
  (h.prod k).congr (disjointIso r s f g).symm

def many (I : Type) (r : Route A) : Route (I × A) where
  link := ⟨fun i => (i.1,r.link.f i.2),fun i => (i.1,r.link.g i.2),
    fun _ => Prod.ext rfl (r.link.left _),fun _ => Prod.ext rfl (r.link.right _)⟩
  res i := r.res i.2

def along (f : I → A → A) (i : I × A) := (i.1,f i.1 i.2)

def manyIso (r : Route A) (f : I → A → A) :
    Iso ((many I r).States (along f)) ((i : I) → r.States (f i)) where
  toFun u i := ⟨fun a => u.val (i,a), fun a => u.property (i,a)⟩
  invFun v := ⟨fun i => (v i.1).val i.2,fun i => (v i.1).property i.2⟩
  left _ := rfl
  right _ := rfl

def rename (r : Route A) (e : Iso A B) : Route B where
  link := ⟨fun b => e.toFun (r.link.f (e.invFun b)),fun b => e.toFun (r.link.g (e.invFun b)),
    fun b => by rw [e.left,r.link.left,e.right],fun b => by rw [e.left,r.link.right,e.right]⟩
  res b := r.res (e.invFun b)

def renameIso (r : Route A) (e : Iso A B) (f : A → A) (g : B → B)
    (comm : ∀ i, g (e.toFun i) = e.toFun (f i)) :
    Iso ((r.rename e).States g) (r.States f) where
  toFun u := ⟨u.val ∘ e.toFun, by
    intro i j
    have h := u.property (e.toFun i) j
    simp only [rename,comm,e.left] at h
    exact h⟩
  invFun u := ⟨u.val ∘ e.invFun, by
    intro i j
    obtain ⟨i,rfl⟩ := e.surj i
    simp only [rename,comm,e.left,Function.comp_apply]
    exact u.property i j⟩
  left u := Subtype.ext (funext fun i => congrArg u.val (e.right i))
  right u := Subtype.ext (funext fun i => congrArg u.val (e.left i))

def single (A : Type) : Route A := ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,fun _ => 1⟩

theorem once (f : A → A) (hf : ∀ i, f (f i) = i) (h : Cost (Inv f) n) :
    Cost ((single A).States f) n := by
  have he : cube f = f := funext fun i => hf (f i)
  rw [← he] at h
  exact h.congr (phaseIso f)

end Route
end Count.Profile
