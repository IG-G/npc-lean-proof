import CountBase

/-! Cardinalities by duplicate-free exhaustive lists. Every counted type
in the main statement has a proof of finiteness. -/
namespace Count
open Lift
variable {A B : Type} {n m : Nat}

def Size (A : Type) (n : Nat) : Prop := ∃ l : Cover A, l.xs.length = n

noncomputable def card (A : Type) : Nat := by
  classical
  exact if h : Nonempty (Cover A) then (Classical.choice h).xs.length else 0

theorem Size.eq (h : Size A n) : card A = n := by
  obtain ⟨l,rfl⟩ := h
  have ex : Nonempty (Cover A) := ⟨l⟩
  let k := Classical.choice ex
  have e : k.xs.Perm l.xs := (List.perm_ext_iff_of_nodup k.nodup l.nodup).mpr
    (fun x => ⟨fun _ => l.all x,fun _ => k.all x⟩)
  rw [card,dite_eq_left ex]
  exact e.length_eq

theorem Size.congr (h : Size A n) (e : Iso A B) : Size B n := by
  obtain ⟨l,rfl⟩ := h
  refine ⟨⟨l.xs.map e.toFun,List.Pairwise.map _ (fun _ _ ne eq => ne (e.inj eq)) l.nodup,
    fun b => List.mem_map.mpr ⟨e.invFun b,l.all _,e.right b⟩⟩,List.length_map _⟩

theorem Size.prod (h : Size A n) (k : Size B m) : Size (A × B) (n*m) := by
  obtain ⟨l,rfl⟩ := h
  obtain ⟨r,rfl⟩ := k
  exact ⟨_,GraphSlots.cross_length l r⟩

theorem size_fin (n : Nat) : Size (Fin n) n := ⟨Cover.fin n,List.length_ofFn⟩

theorem Size.part (h : Size A n) (p : A → Prop) :
    Size {a // p a} (card {a // p a}) := by
  classical
  obtain ⟨l,_⟩ := h
  let f (a : A) : Option {x // p x} := if ha : p a then some ⟨a,ha⟩ else none
  have fst (a : A) (b : {x // p x}) (e : f a = some b) : a = b.val := by
    unfold f at e
    split at e
    · exact congrArg Subtype.val (Option.some.inj e)
    · contradiction
  let k : Cover {a // p a} := ⟨l.xs.filterMap f,
    List.Pairwise.filterMap f (by
      intro i j ne b e c d eq
      subst c
      exact ne ((fst i b e).trans (fst j b d).symm)) l.nodup,
    fun b => List.mem_filterMap.mpr ⟨b.val,l.all _,by simp [f,b.property]⟩⟩
  exact ⟨k,(Size.eq (n := k.xs.length) ⟨k,rfl⟩).symm⟩

noncomputable def numbering (l : Cover A) : Iso (Fin l.xs.length) A := by
  apply Iso.ofBijective l.xs.get
  constructor
  · intro i j e
    have nd := List.pairwise_iff_getElem.mp l.nodup
    apply Fin.ext
    have a : ¬ i.val < j.val := fun lt => nd _ _ i.isLt j.isLt lt e
    have b : ¬ j.val < i.val := fun lt => nd _ _ j.isLt i.isLt lt e.symm
    omega
  · exact fun a => List.mem_iff_get.mp (l.all a)

def Iso.dom {C : Type} (e : Iso A B) : Iso (A → C) (B → C) :=
  ⟨fun f => f ∘ e.invFun,fun f => f ∘ e.toFun,
    fun f => funext (fun x => by simp only [Function.comp_apply,e.left]),
    fun f => funext (fun x => by simp only [Function.comp_apply,e.right])⟩

private def split (n : Nat) : Iso (Fin (n+1) → A) (A × (Fin n → A)) where
  toFun f := (f 0,fun j => f j.succ)
  invFun v := Fin.cases v.1 v.2
  left f := by funext i; cases i using Fin.cases <;> rfl
  right _ := rfl

theorem Size.arr (h : Size A n) (k : Size B m) : Size (A → B) (m^n) := by
  have count (j : Nat) : Size (Fin j → B) (m^j) := by
    induction j with
    | zero =>
      rw [Nat.pow_zero]
      exact ⟨⟨[fun i => Fin.elim0 i],by simp,
        fun f => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)⟩,rfl⟩
    | succ j ih =>
      rw [Nat.pow_succ,Nat.mul_comm]
      exact (k.prod ih).congr (split j).symm
  obtain ⟨l,rfl⟩ := h
  exact (count _).congr (numbering l).dom

theorem size_bits (l : Cover A) : Size (A → Bool) (2^l.xs.length) :=
  Size.arr ⟨l,rfl⟩ ⟨GraphSlots.bits,rfl⟩

theorem size_net (a : TreeTime.Net) : Size (Labellings a) (card (Labellings a)) :=
  (size_bits a.wires).part a.network.Holds

#print axioms Size.arr
#print axioms Size.eq
#print axioms size_net
end Count
