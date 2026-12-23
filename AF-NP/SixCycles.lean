import SixArcs
import SixTable

/-! The two marker counts determine the whole score. The extra three
states in the second count track the total arc length modulo three.
The orbit tests used here reduce inside the kernel. -/
namespace Six
open Count Count.Profile

variable {A : Type}

namespace Orbit

/-- A finite certificate for an orbit count. One label is used for
each orbit and every point reaches its labelled representative. -/
def Cert {B : Type} (f : B → B) {k : Nat}
    (lab : B → Fin k) (rep : Fin k → B) (steps : B → Nat) : Prop :=
  (∀ i, lab (rep i) = i) ∧
  ∀ x, lab (f x) = lab x ∧ iter f (steps x) x = rep (lab x)

private theorem certSize {B : Type} {f : B → B} {k : Nat}
    {lab : B → Fin k} {rep : Fin k → B} {steps : B → Nat}
    (h : Cert f lab rep steps) : Size (Inv f) (2^k) := by
  have fixed (u : Inv f) (x : B) (n : Nat) : u.val (iter f n x) = u.val x := by
    induction n with
    | zero => rfl
    | succ n ih => exact (u.property _).trans ih
  refine ((size_fin k).arr (show Size Bool 2 from ⟨GraphSlots.bits,rfl⟩)).congr
    ⟨fun v => ⟨v ∘ lab,fun x => congrArg v (h.2 x).1⟩,
      fun u => u.val ∘ rep,fun v => ?_,fun u => ?_⟩
  · exact funext fun i => congrArg v (h.1 i)
  · apply Subtype.ext
    funext x
    exact (congrArg u.val (h.2 x).2.symm).trans (fixed _ _ _)

private abbrev Outside (m : I → A) := {x : A // ∀ i, x ≠ m i}

private noncomputable def splitInv {C : A → A} {m : I → A} {p : I → I}
    (inj : Function.Injective m)
    (jump : ∀ i, C (m i) = m (p i))
    (rest : ∀ x, (∀ i, x ≠ m i) → C x = x) :
    Iso (Inv C) (Inv p × (Outside m → Bool)) := by
  classical
  let split (u : Inv C) : Inv p × (Outside m → Bool) :=
    (⟨u.val ∘ m, fun i => (congrArg u.val (jump i).symm).trans (u.property (m i))⟩,
      fun x => u.val x.val)
  apply Iso.ofBijective split
  constructor
  · intro u v eq
    apply Subtype.ext
    funext x
    by_cases h : ∃ i, x = m i
    · obtain ⟨i,rfl⟩ := h
      exact congrArg (fun y => y.1.val i) eq
    · exact congrArg (fun y => y.2 ⟨x,fun i e => h ⟨i,e⟩⟩) eq
  · intro b
    let u : A → Bool := fun x =>
      if h : ∃ i, x = m i then b.1.val (Classical.choose h)
      else b.2 ⟨x,fun i e => h ⟨i,e⟩⟩
    have hu (i : I) : u (m i) = b.1.val i := by
      have ex : ∃ j, m i = m j := ⟨i,rfl⟩
      simp only [u,dite_eq_left ex,inj (Classical.choose_spec ex).symm]
    have ok : ∀ x, u (C x) = u x := by
      intro x
      by_cases h : ∃ i, x = m i
      · obtain ⟨i,rfl⟩ := h
        rw [jump,hu,hu,b.1.property]
      · rw [rest x (fun i e => h ⟨i,e⟩)]
    refine ⟨⟨u,ok⟩,Prod.ext (Subtype.ext (funext hu)) ?_⟩
    funext x
    have no : ¬ ∃ i, x.val = m i := fun ⟨i,e⟩ => x.property i e
    change u x.val = b.2 x
    simp only [u,dite_eq_right no]

private def label (i : I) : Fin 6 :=
  Fin.ofNat 6 (if i.val < 6 then i.val / 2 else min i.val (17-i.val) - 3)

private def representative (i : Fin 6) : I :=
  Fin.ofNat 12 (if i.val < 3 then 2*i.val else i.val+3)

private theorem pairSize : Size (Inv mate) (2^6) := by
  refine certSize (lab := label) (rep := representative)
    (steps := fun i => if i = representative (label i) then 0 else 1) ?_
  unfold Cert
  decide +kernel

end Orbit

/-- Six disjoint transpositions, with no restriction on the number
of unmarked points. -/
theorem target_cycles (l : Lift.Cover A) {C : Lift.Perm A} {m : I → A}
    (h : Target C.f m) : Completion.cycles C.f l.xs + 6 = l.xs.length := by
  let n := card (Orbit.Outside m)
  have ex : Size (Orbit.Outside m) n :=
    (show Size A l.xs.length from ⟨l,rfl⟩).part _
  have sides := ex.arr (show Size Bool 2 from ⟨GraphSlots.bits,rfl⟩)
  have lhs := (Orbit.pairSize.prod sides).congr
    (Orbit.splitInv h.inj h.swap h.fix).symm
  have ident (B : Type) (v : Lift.Cover B) : Size (Inv (@id B)) (2^v.xs.length) :=
    (size_bits v).congr ⟨fun b => ⟨b,fun _ => rfl⟩,fun b => b.val,
      fun _ => rfl,fun _ => rfl⟩
  have rhs := ((ident I (Lift.Cover.fin 12)).prod sides).congr
    (Orbit.splitInv (C := id) (p := id) h.inj (fun _ => rfl) (fun _ _ => rfl)).symm
  rw [← Nat.pow_add] at lhs rhs
  have h1 := count_of_size l C.f C.inj lhs
  have h2 := (Nat.pow_right_inj (by decide : 1 < 2)).mp
    ((ident A l).eq.symm.trans rhs.eq)
  rw [show (Lift.Cover.fin 12).xs.length = 12 by rfl] at h2
  omega


namespace Orbit

variable {B : Type} {m : I → A} {s : I → I} {d : Vec}

/-- When the first marker jump is removed, an arc starts from
the mate of its old starting point. All other steps are unchanged. -/
private theorem removeJump {C R T : Lift.Perm A}
    (tar : Target C.f m) (eq : T.f = R.g ∘ C.f)
    (ar : Arcs T.f m s d) (cov : Covered T.f m) :
    Arcs R.g m (s ∘ mate) (d ∘ mate) ∧ Covered R.g m := by
  have move (i : I) (j : Nat) (hj : 0 < j) (le : j ≤ d i) :
      iter R.g j (m (mate i)) = iter T.f j (m i) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [iter,iter]
      by_cases h : j = 0
      · subst j
        simp only [iter,eq,Function.comp_apply,tar.swap]
      rw [ih (by omega) (by omega)]
      exact (congrFun eq _ |>.trans
        (congrArg R.g (tar.fix _ (ar.inside i j (by omega) le)))).symm
  have start (i : I) (j : Nat) (hj : 0 < j) (le : j ≤ d (mate i)) :
      iter R.g j (m i) = iter T.f j (m (mate i)) := by
    simpa only [mate_mate] using move (mate i) j hj le
  refine ⟨⟨fun i => ar.pos _,fun i => ?_,fun i j hj lt u => ?_⟩,?_⟩
  · exact (start i _ (ar.pos _) (Nat.le_refl _)).trans (ar.stop _)
  · rw [start i j hj (Nat.le_of_lt lt)]
    exact ar.inside _ _ hj lt _
  · intro x
    obtain ⟨i,j,lt,rfl⟩ := ar.locate cov x
    by_cases hz : j = 0
    · exact ⟨i,j,by subst j; rfl⟩
    exact ⟨mate i,j,move _ _ (by omega) (Nat.le_of_lt lt)⟩

private abbrev Flow (f : A → A) (step : B → B) :=
  {u : A → B // ∀ x, u (f x) = step (u x)}

private abbrev Reduced (s : I → I) (d : Vec) (step : B → B) :=
  {u : I → B // ∀ i, u (s i) = iter step (d i) (u i)}

/-- Values on markers determine the values in arc interiors, for any
transport function on colours. -/
private noncomputable def compress {f : A → A} (step : B → B)
    (inj : Function.Injective f) (mi : Function.Injective m)
    (ar : Arcs f m s d) (cov : Covered f m) :
    Iso (Flow f step) (Reduced s d step) := by
  have go (u : Flow f step) (x : A) (t : Nat) :
      u.val (iter f t x) = iter step t (u.val x) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iter,iter,u.property,ih]
  let res (u : Flow f step) : Reduced s d step :=
    ⟨u.val ∘ m,fun i => (congrArg u.val (ar.stop i).symm).trans (go u _ _)⟩
  apply Iso.ofBijective res
  constructor
  · intro u v eq
    exact Subtype.ext (map_unique cov
      (fun i => congrArg (fun y => y.val i) eq) u.property v.property)
  · intro b
    have ex (x : A) : ∃ y : B, ∀ i j, j < d i → iter f j (m i) = x →
        y = iter step j (b.val i) := by
      obtain ⟨i,j,lt,rfl⟩ := ar.locate cov x
      refine ⟨iter step j (b.val i),fun k l lt' eq => ?_⟩
      obtain ⟨rfl,rfl⟩ := ar.distinct inj mi lt' lt eq
      rfl
    let u : A → B := fun x => Classical.choose (ex x)
    have atStep (i j) (lt : j < d i) :
        u (iter f j (m i)) = iter step j (b.val i) :=
      Classical.choose_spec (ex _) i j lt rfl
    have onMark (i : I) : u (m i) = b.val i := atStep i 0 (ar.pos i)
    have ok (x) : u (f x) = step (u x) := by
      obtain ⟨i,j,lt,rfl⟩ := ar.locate cov x
      rw [atStep _ _ lt]
      change u (iter f (j+1) (m i)) = iter step (j+1) (b.val i)
      by_cases next : j+1 < d i
      · exact atStep _ _ next
      rw [show j+1 = d i by omega,ar.stop,onMark,b.property]
    exact ⟨⟨u,ok⟩,Subtype.ext (funext onMark)⟩

end Orbit


/-- The extra phase advances by the length of the arc, modulo three. -/
def spin (s : I → I) (d : Vec) (z : I × Fin 3) : I × Fin 3 :=
  (s z.1,z.2 + Fin.ofNat 3 (d z.1))

namespace Orbit

private def shift (v : Fin 3 → Bool) (j : Fin 3) : Bool := v (j+2)

private def trivialFlow (r : Lift.Perm A) :
    Iso (Inv r.f) (Flow r.g (id : Bool → Bool)) where
  toFun u := ⟨u.val,fun x => by
    change u.val (r.g x) = u.val x
    simpa only [r.right] using (u.property (r.g x)).symm⟩
  invFun v := ⟨v.val,fun x => by
    simpa only [r.left,id] using (v.property (r.f x)).symm⟩
  left _ := rfl
  right _ := rfl

private def phaseFlow (r : Lift.Perm A) :
    Iso (Phase r.f) (Flow r.g shift) where
  toFun u := ⟨u.val,fun x => by
    funext j
    have eq := u.property (r.g x) (j+2)
    rw [r.right,(by decide : ∀ k : Fin 3, k + 2 + 1 = k) j] at eq
    exact eq.symm⟩
  invFun v := ⟨v.val,fun x j => by
    have eq := congrFun (v.property (r.f x)) (j+1)
    rw [r.left,shift,(by decide : ∀ k : Fin 3, k + 1 + 2 = k) j] at eq
    exact eq.symm⟩
  left _ := rfl
  right _ := rfl

private def trivialReduced (s : I → I) (d : Vec) :
    Iso (Reduced s d (id : Bool → Bool)) (Inv s) := by
  have trivial (b : Bool) (j : Nat) : iter id j b = b := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  exact ⟨fun u => ⟨u.val,fun i => (u.property i).trans (trivial _ _)⟩,
      fun v => ⟨v.val,fun i => (v.property i).trans (trivial _ _).symm⟩,fun _ => rfl,fun _ => rfl⟩

private theorem shift_iter (n : Nat) (v : Fin 3 → Bool) (j : Fin 3) :
    iter shift n v (j + Fin.ofNat 3 n) = v j := by
  induction n with
  | zero =>
    rw [(by decide : ∀ k : Fin 3, k + Fin.ofNat 3 0 = k) j]
    rfl
  | succ n ih =>
    rw [iter,shift,show Fin.ofNat 3 (n+1) = Fin.ofNat 3 n + 1 from (Fin.ofNat_add n 1).symm,
        (by decide : ∀ k l : Fin 3, k + (l+1) + 2 = k+l) j (Fin.ofNat 3 n)]
    exact ih

private def phaseReduced (s : I → I) (d : Vec) :
    Iso (Reduced s d shift) (Inv (spin s d)) where
  toFun u := ⟨fun z => u.val z.1 z.2,fun z => by
    change u.val (s z.1) (z.2 + Fin.ofNat 3 (d z.1)) = u.val z.1 z.2
    rw [u.property,shift_iter]⟩
  invFun v := ⟨fun i j => v.val (i,j),fun i => by
    funext j
    obtain ⟨k,hk⟩ := (by decide : ∀ a b : Fin 3, ∃ k : Fin 3, k + b = a) j (Fin.ofNat 3 (d i))
    rw [← hk,shift_iter]
    exact v.property (i,k)⟩
  left _ := rfl
  right _ := rfl

private theorem spin_inj {s : I → I} (h : Function.Injective s) (d : Vec) :
    Function.Injective (spin s d) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  have same := h (show s i = s k from congrArg Prod.fst eq)
  subst k
  have jEq : j + Fin.ofNat 3 (d i) = l + Fin.ofNat 3 (d i) := congrArg Prod.snd eq
  exact congrArg (Prod.mk i) ((by decide : ∀ x y z : Fin 3, x+z = y+z → x = y) _ _ _ jEq)

end Orbit


def Pat.first (p : Pat) : I → I := p.ret ∘ mate

def Pat.phased (p : Pat) : I × Fin 3 → I × Fin 3 :=
  spin p.first (fun i => p.r[(mate i).val]?.getD 0)

def small := Lift.Cover.fin 12
def triple := GraphSlots.cross small (Lift.Cover.fin 3)

theorem score_of_arcs (l : Lift.Cover A) (C R T : Lift.Perm A) (m : I → A)
    (p : Pat) (q : Vec)
    (tar : Target C.f m) (eq : T.f = R.g ∘ C.f)
    (ar : Arcs T.f m p.ret (p.seg q)) (cov : Covered T.f m) :
    Completion.cycles C.f l.xs + 6 = l.xs.length ∧
    Completion.cycles R.f l.xs = Completion.cycles p.first small.xs ∧
    Completion.cycles (cube R.f) l.xs = Completion.cycles p.phased triple.xs := by
  obtain ⟨av,cv⟩ := Orbit.removeJump tar eq ar cov
  have iv : Function.Injective R.g := R.inv.inj
  have si : Function.Injective p.first := av.inj iv tar.inj
  refine ⟨target_cycles l tar,?_,?_⟩
  · have iso := ((Orbit.trivialFlow R).trans
      (Orbit.compress _ iv tar.inj av cv)).trans (Orbit.trivialReduced _ _)
    exact count_of_size l _ R.inj ((inv_size small p.first si).congr iso.symm)
  · have iso := (((phaseIso R.f).trans (Orbit.phaseFlow R)).trans
      (Orbit.compress _ iv tar.inj av cv)).trans (Orbit.phaseReduced _ _)
    have eql : p.phased = spin (p.ret ∘ mate) (p.seg q ∘ mate) := by
      funext z
      unfold Pat.phased Pat.first spin Pat.seg
      simp only [Function.comp_apply,Fin.ofNat,Nat.add_mul_mod_self_left]
    rw [eql]
    exact count_of_size l _ (R.inj.comp (R.inj.comp R.inj))
      ((inv_size triple _ (Orbit.spin_inj si _)).congr iso.symm)

#print axioms score_of_arcs


namespace Orbit

private theorem firstCount (p : Pat) (k : Nat) [NeZero k]
    (labels reps travel : List Nat)
    (inj : ∀ i j, p.first i = p.first j → i = j)
    (h : Cert p.first
      (fun x => Fin.ofNat k (labels.getD x.val 0))
      (fun i => Fin.ofNat 12 (reps.getD i.val 0))
      (fun x => travel.getD x.val 0)) :
    Completion.cycles p.first small.xs = k :=
  count_of_size small _ (fun {_ _} => inj _ _) (certSize h)

private def index (z : I × Fin 3) : Nat := z.1.val * 3 + z.2.val

private def pair (n : Nat) : I × Fin 3 := (Fin.ofNat 12 (n/3),Fin.ofNat 3 n)

private theorem phaseCount (p : Pat) (k : Nat) [NeZero k]
    (labels reps travel : List Nat)
    (inj : ∀ i j, p.first i = p.first j → i = j)
    (repsOk : ∀ i : Fin k, Fin.ofNat k (labels.getD (index (pair (reps.getD i.val 0))) 0) = i)
    (h : ∀ i : I, ∀ j : Fin 3,
      Fin.ofNat k (labels.getD (index (p.phased (i,j))) 0) =
        Fin.ofNat k (labels.getD (index (i,j)) 0) ∧
      iter p.phased (travel.getD (index (i,j)) 0) (i,j) =
        pair (reps.getD (Fin.ofNat k (labels.getD (index (i,j)) 0)).val 0)) :
    Completion.cycles p.phased triple.xs = k := by
  refine count_of_size triple _ (spin_inj (s := p.first) (fun {_ _} => inj _ _) _)
    (certSize (steps := fun z => travel.getD (index z) 0)
      (lab := fun z => Fin.ofNat k (labels.getD (index z) 0))
      (rep := fun i => pair (reps.getD i.val 0)) ⟨repsOk,fun z => h z.1 z.2⟩)

end Orbit

private theorem countsA : Completion.cycles patA.first small.xs = 7 ∧
    Completion.cycles patA.phased triple.xs = 7 := by
  have inj : ∀ i j, patA.first i = patA.first j → i = j := by decide +kernel
  constructor
  · apply Orbit.firstCount patA 7
      [0,1,2,1,0,3,4,5,6,5,4,3]
      [0,1,2,5,6,7,8]
      [0,0,0,1,1,0,0,0,0,1,1,1] inj
    unfold Orbit.Cert
    decide +kernel
  · apply Orbit.phaseCount patA 7
      [0,0,0,1,1,1,2,2,2,1,1,1,0,0,0,3,3,3,4,4,4,5,5,5,6,6,6,5,5,5,4,4,4,3,3,3]
      [0,3,6,15,18,21,24]
      [0,4,2,0,2,4,0,2,1,3,5,1,3,1,5,0,2,4,0,2,4,0,2,4,0,1,2,3,5,1,3,5,1,3,5,1] inj <;> decide +kernel

theorem scoreA (l : Lift.Cover A) (C R T : Lift.Perm A) (m : I → A)
    (q : Vec) (tar : Target C.f m) (eq : T.f = R.g ∘ C.f)
    (ar : Arcs T.f m patA.ret (patA.seg q)) (cov : Covered T.f m) :
    Completion.cycles C.f l.xs + 6 = l.xs.length ∧
    Completion.cycles R.f l.xs = 7 ∧ Completion.cycles (cube R.f) l.xs = 7 := by
  have h := score_of_arcs l C R T m patA q tar eq ar cov
  rwa [countsA.1,countsA.2] at h

#print axioms scoreA

private theorem countsB : Completion.cycles patB.first small.xs = 5 ∧
    Completion.cycles patB.phased triple.xs = 5 := by
  have inj : ∀ i j, patB.first i = patB.first j → i = j := by decide +kernel
  constructor
  · apply Orbit.firstCount patB 5
      [0,1,1,2,1,2,2,0,3,4,3,0]
      [0,1,3,8,9]
      [0,0,1,0,2,1,2,2,0,0,1,1] inj
    unfold Orbit.Cert
    decide +kernel
  · apply Orbit.phaseCount patB 5
      [0,0,0,1,1,1,1,1,1,2,2,2,1,1,1,2,2,2,2,2,2,0,0,0,3,3,3,4,4,4,3,3,3,0,0,0]
      [0,3,9,24,27]
      [0,6,3,0,3,6,7,1,4,0,6,3,2,5,8,4,1,7,2,8,5,5,2,8,0,4,2,0,2,1,3,1,5,1,7,4] inj <;> decide +kernel

theorem scoreB (l : Lift.Cover A) (C R T : Lift.Perm A) (m : I → A)
    (q : Vec) (tar : Target C.f m) (eq : T.f = R.g ∘ C.f)
    (ar : Arcs T.f m patB.ret (patB.seg q)) (cov : Covered T.f m) :
    Completion.cycles C.f l.xs + 6 = l.xs.length ∧
    Completion.cycles R.f l.xs = 5 ∧ Completion.cycles (cube R.f) l.xs = 5 := by
  have h := score_of_arcs l C R T m patB q tar eq ar cov
  rwa [countsB.1,countsB.2] at h

#print axioms scoreB

private theorem countsC : Completion.cycles patC.first small.xs = 5 ∧
    Completion.cycles patC.phased triple.xs = 7 := by
  have inj : ∀ i j, patC.first i = patC.first j → i = j := by decide +kernel
  constructor
  · apply Orbit.firstCount patC 5
      [0,1,2,1,0,3,0,0,3,0,4,0]
      [0,1,2,5,10]
      [0,0,0,1,5,0,4,2,1,3,0,1] inj
    unfold Orbit.Cert
    decide +kernel
  · apply Orbit.phaseCount patC 7
      [0,1,2,3,3,3,4,4,4,3,3,3,1,2,0,5,5,5,2,0,1,2,0,1,5,5,5,0,1,2,6,6,6,0,1,2]
      [0,1,2,3,6,15,30]
      [0,0,0,0,2,4,0,2,1,3,5,1,5,5,5,0,4,2,4,4,4,2,2,2,3,1,5,3,3,3,0,1,2,1,1,1] inj <;> decide +kernel

theorem scoreC (l : Lift.Cover A) (C R T : Lift.Perm A) (m : I → A)
    (q : Vec) (tar : Target C.f m) (eq : T.f = R.g ∘ C.f)
    (ar : Arcs T.f m patC.ret (patC.seg q)) (cov : Covered T.f m) :
    Completion.cycles C.f l.xs + 6 = l.xs.length ∧
    Completion.cycles R.f l.xs = 5 ∧ Completion.cycles (cube R.f) l.xs = 7 := by
  have h := score_of_arcs l C R T m patC q tar eq ar cov
  rwa [countsC.1,countsC.2] at h

#print axioms scoreC

private theorem countsD : Completion.cycles patD.first small.xs = 3 ∧
    Completion.cycles patD.phased triple.xs = 5 := by
  have inj : ∀ i j, patD.first i = patD.first j → i = j := by decide +kernel
  constructor
  · apply Orbit.firstCount patD 3
      [0,1,1,0,0,2,2,0,0,1,2,2]
      [0,1,5]
      [0,0,1,2,1,0,3,4,3,2,2,1] inj
    unfold Orbit.Cert
    decide +kernel
  · apply Orbit.phaseCount patD 5
      [0,1,2,3,3,3,3,3,3,2,0,1,2,0,1,4,4,4,4,4,4,1,2,0,1,2,0,3,3,3,4,4,4,4,4,4]
      [0,1,2,3,15]
      [0,0,0,0,3,6,7,1,4,2,2,2,1,1,1,0,8,4,3,11,7,4,4,4,3,3,3,2,5,8,6,2,10,9,5,1] inj <;> decide +kernel

theorem scoreD (l : Lift.Cover A) (C R T : Lift.Perm A) (m : I → A)
    (q : Vec) (tar : Target C.f m) (eq : T.f = R.g ∘ C.f)
    (ar : Arcs T.f m patD.ret (patD.seg q)) (cov : Covered T.f m) :
    Completion.cycles C.f l.xs + 6 = l.xs.length ∧
    Completion.cycles R.f l.xs = 3 ∧ Completion.cycles (cube R.f) l.xs = 5 := by
  have h := score_of_arcs l C R T m patD q tar eq ar cov
  rwa [countsD.1,countsD.2] at h

#print axioms scoreD

private theorem countsE : Completion.cycles patE.first small.xs = 3 ∧
    Completion.cycles patE.phased triple.xs = 3 := by
  have inj : ∀ i j, patE.first i = patE.first j → i = j := by decide +kernel
  constructor
  · apply Orbit.firstCount patE 3
      [0,0,0,0,0,1,0,0,0,0,2,0]
      [0,5,10]
      [0,3,4,7,6,0,5,9,8,2,0,1] inj
    unfold Orbit.Cert
    decide +kernel
  · apply Orbit.phaseCount patE 3
      [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,0,0,0]
      [0,15,30]
      [0,10,20,13,23,3,4,14,24,17,27,7,16,26,6,0,1,2,25,5,15,9,19,29,8,18,28,22,2,12,0,1,2,1,11,21] inj <;> decide +kernel

theorem scoreE (l : Lift.Cover A) (C R T : Lift.Perm A) (m : I → A)
    (q : Vec) (tar : Target C.f m) (eq : T.f = R.g ∘ C.f)
    (ar : Arcs T.f m patE.ret (patE.seg q)) (cov : Covered T.f m) :
    Completion.cycles C.f l.xs + 6 = l.xs.length ∧
    Completion.cycles R.f l.xs = 3 ∧ Completion.cycles (cube R.f) l.xs = 3 := by
  have h := score_of_arcs l C R T m patE q tar eq ar cov
  rwa [countsE.1,countsE.2] at h

#print axioms scoreE

private theorem countsF : Completion.cycles patF.first small.xs = 1 ∧
    Completion.cycles patF.phased triple.xs = 3 := by
  have inj : ∀ i j, patF.first i = patF.first j → i = j := by decide +kernel
  constructor
  · apply Orbit.firstCount patF 1
      [0,0,0,0,0,0,0,0,0,0,0,0]
      [0]
      [0,5,8,11,10,4,3,7,6,9,2,1] inj
    unfold Orbit.Cert
    decide +kernel
  · apply Orbit.phaseCount patF 3
      [0,1,2,1,2,0,0,1,2,2,0,1,2,0,1,0,1,2,2,0,1,2,0,1,2,0,1,1,2,0,1,2,0,0,1,2]
      [0,1,2]
      [0,0,0,5,5,5,8,8,8,11,11,11,10,10,10,4,4,4,3,3,3,7,7,7,6,6,6,9,9,9,2,2,2,1,1,1] inj <;> decide +kernel

theorem scoreF (l : Lift.Cover A) (C R T : Lift.Perm A) (m : I → A)
    (q : Vec) (tar : Target C.f m) (eq : T.f = R.g ∘ C.f)
    (ar : Arcs T.f m patF.ret (patF.seg q)) (cov : Covered T.f m) :
    Completion.cycles C.f l.xs + 6 = l.xs.length ∧
    Completion.cycles R.f l.xs = 1 ∧ Completion.cycles (cube R.f) l.xs = 3 := by
  have h := score_of_arcs l C R T m patF q tar eq ar cov
  rwa [countsF.1,countsF.2] at h

#print axioms scoreF

#print axioms target_cycles
end Six
