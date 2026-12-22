import ProfileConstruction
import ProfileTimeRoutingBase
import CountWords

/-! A concrete choice of the marked edge list. Only the unused complement
has an unspecified numbering. Its order is irrelevant to the output code. -/
namespace Count.Profile.Emit
open TreeTime GraphSAT
open GraphSlots (Occ vertex cross occCover cross_length)

structure Data where
  a : Net
  L : List a.V

variable {X : Type} {e : X → TreeTime.D}

theorem get_time {A : X → Type} (k : ∀ x, Key (A x)) (l : ∀ x, List (A x))
    (i : ∀ x, Fin (l x).length) (hl : P e (fun x => (k x).pack (l x)))
    (hi : P e (fun x => Key.fin _ (i x))) :
    P e (fun x => k x ((l x).get (i x))) := by
  refine (dropTime (l := fun x => (l x).map (k x).code)
    (a := fun x => (i x).val) hl hi).fst.cast ?_
  intro x
  have h : (i x).val < ((l x).map (k x).code).length := by
    rw [List.length_map]
    exact (i x).isLt
  rw [List.drop_eq_getElem_cons h,List.getElem_map]
  rfl

theorem number_time {A : X → Type} (k : ∀ x, Key (A x)) (l : ∀ x, Lift.Cover (A x))
    (i : ∀ x, A x) (hl : P e (fun x => (k x).pack (l x).xs))
    (hi : P e (fun x => k x (i x))) :
    P e (fun x => Key.fin _ ((numbering (l x)).invFun (i x))) := by
  classical
  refine (P.idxOf (xs := fun x => (l x).xs.map (k x).code) hl hi).cast ?_
  intro x
  rw [Key.idxOf_map]
  have lt := List.idxOf_lt_length_iff.mpr ((l x).all (i x))
  have eq : (numbering (l x)).toFun ⟨_,lt⟩ = i x := List.getElem_idxOf lt
  have h := (numbering (l x)).inj (eq.trans ((numbering (l x)).right _).symm)
  exact congrArg (Key.fin _) h

namespace Data
noncomputable section
variable (d : Data)

def code := TreeTime.D.pair d.a.code (d.a.wkey.pack d.L)
abbrev f := formula d.a
abbrev Entry := Edge d.f.V d.f.Q ⊕ Fin d.L.length × Bool
def entryKey : Key d.Entry := d.f.edgeKey.sum ((Key.fin _).prod Key.bits)
def entries : Lift.Cover d.Entry :=
  combine (edges d.f.vars d.f.clauses) (cross (Lift.Cover.fin d.L.length) GraphSlots.bits)
def T := d.entries.xs.length

theorem count : d.T = markCount d.a d.L := by
  simp [T,entries,combine_length,cross_length,Lift.Cover.fin,GraphSlots.bits,markCount,
    Nat.mul_comm,f]

theorem pos : 0 < d.T := by rw [d.count,markCount_eq]; omega

def idx : Iso (Fin d.T) d.Entry := numbering d.entries

def r : Fin d.T → Edge d.f.V d.f.Q := Sum.elim id (markEdge d.a d.L) ∘ d.idx.toFun

theorem onto : Function.Surjective d.r := by
  intro x
  exact ⟨d.idx.invFun (.inl x),by simp [r,d.idx.right]⟩

def select (x : Fin d.L.length × Bool × Bool) : Occ (Schedule.Ed d.T) :=
  (((d.idx.invFun (.inr (x.1,x.2.1)),.left), x.2.2),x.2.2)

private theorem allocation_exists :
    ∃ (u : Nat) (e : Schedule.Allocation d.T u d.L.length),
      u + 4*d.L.length = 12*d.T ∧ ∀ x, e.toFun (.inr x) = d.select x := by
  have inj : Function.Injective d.select := by
    rintro ⟨i,b,c⟩ ⟨j,t,e⟩ h
    obtain ⟨w,rfl⟩ := Prod.mk.inj h
    have q := congrArg d.idx.toFun (Prod.mk.inj (Prod.mk.inj w).1).1
    change d.idx.toFun (d.idx.invFun (.inr (i,b))) =
      d.idx.toFun (d.idx.invFun (.inr (j,t))) at q
    rw [d.idx.right,d.idx.right] at q
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj q)
    rfl
  let marked := cross (Lift.Cover.fin d.L.length) (cross GraphSlots.bits GraphSlots.bits)
  let all := occCover (Schedule.listed d.T)
  obtain ⟨u,e,n,spec⟩ := complementIso marked all d.select inj
  refine ⟨u,e,?_,spec⟩
  simp only [marked,all,Schedule.listed,occCover,cross_length,GraphSlots.bits,positions,
    Lift.Cover.fin,List.length_ofFn,List.length_cons,List.length_nil] at n
  omega

def M : Marks d.a d.L := by
  let ok := Classical.choose_spec (Classical.choose_spec d.allocation_exists)
  refine ⟨d.T,d.pos,d.r,d.onto,_,Classical.choose (Classical.choose_spec d.allocation_exists),ok.1,?_⟩
  intro i b c
  rw [ok.2]
  change triangles (graph d.f.f) d.r (d.idx.invFun (.inr (i,b)),.left) (c ^^ c) = _
  rw [Bool.xor_self]
  change Sum.inl (graph d.f.f (d.r (d.idx.invFun (.inr (i,b)))) false) = _
  have h : d.r (d.idx.invFun (.inr (i,b))) = markEdge d.a d.L (i,b) := by
    simp [r,d.idx.right]
  rw [h,markEdge_spec]
  rfl

theorem marked (x : Fin d.L.length × Bool × Bool) :
    d.M.e.toFun (.inr x) = d.select x :=
  (Classical.choose_spec (Classical.choose_spec d.allocation_exists)).2 x

variable (d : X → Data) (hd : P e (fun x => (d x).code))
include hd

theorem original_time : P e (fun x => (d x).f.graph.code) :=
  (CNF.graph_uniform (fun x => (d x).f)).pull id
    (formula_time (fun x => (d x).a) hd.fst)

theorem entries_time : P e (fun x => (d x).entryKey.pack (d x).entries.xs) := by
  have h : P e (fun x => TreeTime.D.num (d x).L.length) :=
    (P.length (xs := fun x => (d x).L.map (d x).a.wkey.code) hd.snd).cast
      (fun _ => by rw [List.length_map])
  exact P.combine _ _ _ _ (original_time d hd).fst (P.cross _ _ _ _ h.range (P.const _ _))

theorem T_time : P e (fun x => TreeTime.D.num (d x).T) :=
  (P.length (xs := fun x => (d x).entries.xs.map (d x).entryKey.code)
    (entries_time d hd)).cast (fun _ => by rw [List.length_map]; rfl)

theorem entry_time (i : ∀ x, Fin (d x).T) (hi : P e (fun x => Key.fin _ (i x))) :
    P e (fun x => (d x).entryKey ((d x).idx.toFun (i x))) :=
  get_time (fun x => (d x).entryKey) (fun x => (d x).entries.xs) i (entries_time d hd) hi

theorem idx_time (i : ∀ x, (d x).Entry) (hi : P e (fun x => (d x).entryKey (i x))) :
    P e (fun x => Key.fin _ ((d x).idx.invFun (i x))) :=
  number_time (fun x => (d x).entryKey) (fun x => (d x).entries) i (entries_time d hd) hi

end
end Data
end Count.Profile.Emit
