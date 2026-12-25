import NetworkTime
import Bijection
import TableCheck

/-! Explicit equivalences for counting finite solution types. -/
namespace Count

structure Iso (A B : Type) where
  toFun : A → B
  invFun : B → A
  left : ∀ a, invFun (toFun a) = a
  right : ∀ b, toFun (invFun b) = b

namespace Iso
variable {A B C D : Type}

def refl (A : Type) : Iso A A := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def symm (e : Iso A B) : Iso B A := ⟨e.invFun,e.toFun,e.right,e.left⟩

def trans (e : Iso A B) (d : Iso B C) : Iso A C :=
  ⟨d.toFun ∘ e.toFun,e.invFun ∘ d.invFun,
   fun a => by simp only [Function.comp_apply,d.left,e.left],
   fun b => by simp only [Function.comp_apply,e.right,d.right]⟩

def prod (e : Iso A B) (d : Iso C D) : Iso (A × C) (B × D) :=
  ⟨fun p => (e.toFun p.1,d.toFun p.2),fun q => (e.invFun q.1,d.invFun q.2),
    fun _ => by simp only [e.left,d.left],fun _ => by simp only [e.right,d.right]⟩

theorem inj (e : Iso A B) : Function.Injective e.toFun := by
  intro x y h
  simpa only [e.left] using congrArg e.invFun h

theorem surj (e : Iso A B) : Function.Surjective e.toFun :=
  fun y => ⟨e.invFun y,e.right y⟩

noncomputable def ofBijective (f : A → B)
    (h : Function.Injective f ∧ Function.Surjective f) : Iso A B :=
  ⟨f,fun b => Classical.choose (h.2 b),fun a => h.1 (Classical.choose_spec (h.2 (f a))),
    fun b => Classical.choose_spec (h.2 b)⟩

end Iso

def RowSol (c : List Nat) :=
  {R : Lift.Perm (Fin c.length) // 0 < c.length ∧
    ∀ i, c[i.val]'i.isLt = (R.f (R.f (Lift.physical (R.f i)))).val}

def SatRows (a : TreeTime.CNF) :=
  {s : a.V → Bool // ∀ q, CircuitSAT.Gate.Satisfied s (a.f q)}

def Labellings (a : TreeTime.Net) := {s : a.V → Bool // a.network.Holds s}

end Count
