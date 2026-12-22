import ProfileMemberBase

/-! A ticket is a recognized binary witness of polynomially bounded
length. Framing makes products unambiguous. A final frame with uniquely
determined padding gives fixed-length certificates on a tape. -/
namespace Count.Profile.Member
open TreeTime TapeBridge
open scoped Classical
variable {X Y : Type} {e : X → TreeTime.D} {u : Y → TreeTime.D}
  {a b : X → Nat} {f : FunctionOnWords}

def src (e : X → TreeTime.D) (x : X × Bits) := D.pair (e x.1) (word x.2)

theorem output_bound {v : X → TreeTime.D} (h : P e v) :
    ∃ p : Poly, ∀ x, (v x).size ≤ p.val (e x).size := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.bound,fun x => ?_⟩
  have le := p.cost_bound (e x)
  rw [hp] at le
  omega

theorem bits_length_bound {w : X → Bits} (h : P e (fun x => word (w x))) :
    ∃ p : Poly, ∀ x, (w x).length ≤ p.val (e x).size := by
  obtain ⟨p,hp⟩ := output_bound h
  exact ⟨p,fun x => by have := (Binary.word_bounds (w x)).1; have := hp x; omega⟩

theorem frame_len (w z : Bits) : (frame w z).length = z.length + 2*w.length + 1 := by
  simp [frame]; omega

structure Tickets (e : X → TreeTime.D) (a : X → Nat) where
  ok : X → Bits → Prop
  test : Test (src e) (fun x => ok x.1 x.2)
  count : ∀ x, Size {z // ok x z} (a x)
  bound : ∃ p : Poly, ∀ x z, ok x z → z.length ≤ p.val (e x).size

namespace Tickets

def pull (t : Tickets e a) (r : Y → X) (h : P u (fun y => e (r y))) :
    Tickets u (fun y => a (r y)) where
  ok y := t.ok (r y)
  test := t.test.pull (fun y : Y × Bits => (r y.1,y.2))
    ((h.pull Prod.fst (P.arg (src u)).fst).pair (P.arg (src u)).snd)
  count y := t.count (r y)
  bound := by
    obtain ⟨p,hp⟩ := t.bound
    obtain ⟨q,hq⟩ := output_bound h
    refine ⟨q.subst p,fun y z hz => ?_⟩
    rw [Poly.val_subst]
    exact Nat.le_trans (hp _ _ hz) (p.mono (hq y))

def mask (t : Tickets e a) {q : X → Prop} (h : Test e q) :
    Tickets e (fun x => if q x then a x else 0) where
  ok x z := q x ∧ t.ok x z
  test := (h.pull Prod.fst (P.arg (src e)).fst).and t.test
  count x := by
    by_cases hx : q x
    · rw [ite_eq_left hx]
      exact (t.count x).congr
        ⟨fun z => ⟨z.val,hx,z.property⟩,fun z => ⟨z.val,z.property.2⟩,fun _ => rfl,fun _ => rfl⟩
    · rw [ite_eq_right hx]
      exact empty_size (fun y => hx y.property.1)
  bound := by
    obtain ⟨p,hp⟩ := t.bound
    exact ⟨p,fun x z h => hp x z h.2⟩

def unit (e : X → TreeTime.D) : Tickets e (fun _ => 1) where
  ok _ z := z = []
  test := Test.same (P.arg (src e)).snd (P.const (src e) (word []))
  count _ := ⟨⟨[⟨[],rfl⟩],by simp,fun x => List.mem_singleton.mpr (Subtype.ext x.property)⟩,rfl⟩
  bound := ⟨Poly.lit 0,fun _ z h => by rw [h]; exact Nat.le_refl _⟩

def Framed (z : Bits) : Prop :=
  frame (Compare.splitWord z).1 (Compare.splitWord z).2 = z

theorem framed (x y : Bits) : Framed (frame x y) := by
  simp [Framed,Compare.split_frame]

theorem framed_test : Test word Framed :=
  Test.same (frame_time Compare.split_time.fst Compare.split_time.snd) (P.arg _)

def prod (t : Tickets e a) (s : Tickets e b) : Tickets e (fun x => a x * b x) where
  ok x z := Framed z ∧ t.ok x (Compare.splitWord z).1 ∧ s.ok x (Compare.splitWord z).2
  test := by
    have read := Compare.split_time.pull Prod.snd (P.arg (src e)).snd
    exact (framed_test.pull Prod.snd (P.arg (src e)).snd).and
      ((t.test.pull (fun x : X × Bits => (x.1,(Compare.splitWord x.2).1))
        ((P.arg (src e)).fst.pair read.fst)).and
      (s.test.pull (fun x : X × Bits => (x.1,(Compare.splitWord x.2).2))
        ((P.arg (src e)).fst.pair read.snd)))
  count x := by
    apply ((t.count x).prod (s.count x)).congr
    refine ⟨fun y => ⟨frame y.1.val y.2.val,framed _ _,?_⟩,
      fun z => (⟨(Compare.splitWord z.val).1,z.property.2.1⟩,
                ⟨(Compare.splitWord z.val).2,z.property.2.2⟩),
      fun y => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_), fun z => Subtype.ext z.property.1⟩
    · simp only [Compare.split_frame]
      exact ⟨y.1.property,y.2.property⟩
    · simp only [Compare.split_frame]
    · simp only [Compare.split_frame]
  bound := by
    obtain ⟨p,hp⟩ := t.bound
    obtain ⟨q,hq⟩ := s.bound
    refine ⟨q + Poly.lit 2*p + Poly.lit 1,?_⟩
    rintro x z ⟨valid,h,k⟩
    have h₁ := hp _ _ h
    have h₂ := hq _ _ k
    have eq := frame_len (Compare.splitWord z).1 (Compare.splitWord z).2
    rw [valid] at eq
    simp only [Poly.val]
    omega

private def padded (n : Nat) (z : Bits) :=
  frame z (List.replicate (n-(2*z.length+1)) false)

private theorem padded_time :
    P word (fun z => word (padded z.length (Compare.splitWord z).1)) := by
  have n := CircuitTime.wordLength
  have m := CircuitTime.wordLength.pull _ Compare.split_time.fst
  have k := plus (times (P.const word (D.num 2)) m) (P.const word (D.num 1))
  have rest := dropTime (l := fun z : Bits => List.replicate z.length D.nil) n k
  refine frame_time Compare.split_time.fst (rest.cast ?_)
  intro z
  simp only [word,List.drop_replicate,List.map_replicate]
  rfl

private def verify (t : Tickets word f) (w z : Bits) :=
  t.ok w (Compare.splitWord z).1 ∧ padded z.length (Compare.splitWord z).1 = z

private theorem verify_time (t : Tickets word f) :
    Test (src word) (fun x => verify t x.1 x.2) := by
  have read := Compare.split_time.pull Prod.snd (P.arg (src word)).snd
  have valid := Test.same (padded_time.pull Prod.snd (P.arg (src word)).snd)
    (P.arg (src word)).snd
  exact (t.test.pull (fun x : Bits × Bits => (x.1,(Compare.splitWord x.2).1))
    ((P.arg (src word)).fst.pair read.fst)).and valid

private theorem fixed_length (t : Tickets word f) :
    ∃ p : Poly, ∀ w, Size {u : Fin (p.val w.length) → Bool //
      verify t w (List.ofFn u)} (f w) := by
  obtain ⟨q,hq⟩ := t.bound
  let k := (Poly.lit 4 * Poly.X + Poly.lit 1).subst q
  let p := Poly.lit 2 * k + Poly.lit 1
  refine ⟨p,fun w => ?_⟩
  let m := p.val w.length
  let C := {u : Fin m → Bool // verify t w (List.ofFn u)}
  let read (x : C) : {z // t.ok w z} :=
    ⟨(Compare.splitWord (List.ofFn x.val)).1,x.property.1⟩
  have recover (x : C) : padded m (read x).val = List.ofFn x.val := by
    have e := x.property.2
    rw [List.length_ofFn] at e
    exact e
  apply (t.count w).congr
  refine (Iso.ofBijective read ⟨?_,?_⟩).symm
  · intro x y he
    have e : List.ofFn x.val = List.ofFn y.val := by rw [← recover,he,recover]
    exact Subtype.ext (funext fun i => by
      have g := congrArg (fun z => z[i.val]?) e
      simpa [List.getElem?_ofFn,i.isLt] using g)
  · intro z
    have small := Nat.le_trans (hq w z.val z.property) (q.mono (Binary.word_bounds w).2)
    have len : (padded m z.val).length = m := by
      rw [padded,frame_len,List.length_replicate]
      simp only [m,p,k,Poly.val,Poly.val_subst]
      omega
    obtain ⟨v,hv⟩ : ∃ v : Fin m → Bool, List.ofFn v = padded m z.val := by
      exact ⟨fun i => (padded m z.val)[i.val]'(by omega),List.ext_getElem
        (by rw [List.length_ofFn,len]) (by intro i hi hj; rw [List.getElem_ofFn])⟩
    have ok : verify t w (List.ofFn v) := by
      rw [verify,hv,len]
      simp only [padded,Compare.split_frame]
      exact ⟨z.property,trivial⟩
    exact ⟨⟨v,ok⟩,Subtype.ext (by simp only [read,hv,padded,Compare.split_frame])⟩

/-- Each ticket yields exactly one accepting fixed-length certificate. -/
theorem sharp (t : Tickets word f) : SharpP f := by
  obtain ⟨p,size⟩ := fixed_length t
  let input (x : Bits × Bits) := frame x.1 x.2
  let out (x : Bits × Bits) := [flag (verify t x.1 x.2)]
  have check : P (src word) (fun x => D.bit (flag (verify t x.1 x.2))) := verify_time t
  have code : P (fun x => word (input x)) (fun x => word (out x)) :=
    (check.pull id unframe).pair (P.const _ .nil)
  obtain ⟨g,write,ok⟩ := write_image input out code
  obtain ⟨S,A,m,q,enc,blank,det,halt,read⟩ := readOutput g write
  refine ⟨S,A,m,p,q,enc,blank,det,halt,fun w => ?_⟩
  have eq (z : Fin (p.val w.length) → Bool) :
      m.accept (m.run (frame w (List.ofFn z)) (fun _ => false)
        (q.val (pairLength w (p.val w.length)))).state = flag (verify t w (List.ofFn z)) := by
    rw [← frame_length w z]
    exact read _ _ (ok (w,List.ofFn z))
  unfold Certs
  simp only [eq,flag_iff]
  exact size w

variable {A : Type} {v : A → Nat} {s : Code A}

private def guard (t : Tickets s.src v) (bad : Bool) (w z : Bits) : Prop :=
  (∃ x, s.put x = w ∧ t.ok x z) ∨ ((¬ ∃ x, s.put x = w) ∧ bad = true ∧ z = [])

private theorem guard_time (t : Tickets s.src v) (bad : Bool) :
    Test (src word) (fun x => guard t bad x.1 x.2) := by
  let pair (x : A × Bits) := (s.put x.1,x.2)
  have valid := s.valid.pull Prod.fst (P.arg (src word)).fst
  have domain : Test (src word) (fun x => ∃ y, pair y = x) :=
    valid.congr (by
      rintro ⟨w,z⟩
      exact ⟨fun ⟨x,h⟩ => ⟨(x,z),Prod.ext h rfl⟩,
        fun ⟨x,h⟩ => ⟨x.1,congrArg Prod.fst h⟩⟩)
  have yes := Test.image pair (fun x => t.ok x.1 x.2) domain t.test
  have no := valid.neg.and ((show Test (src word) (fun _ => bad = true) from
    P.const _ _).and (Test.same (P.arg (src word)).snd (P.const _ (word []))))
  apply (yes.or no).congr
  rintro ⟨w,z⟩
  apply or_congr_left
  constructor
  · rintro ⟨⟨x,y⟩,eq,h⟩
    obtain ⟨hw,hy⟩ := Prod.mk.inj eq
    exact ⟨x,hw,hy ▸ h⟩
  · rintro ⟨x,hw,h⟩
    exact ⟨(x,z),Prod.ext hw rfl,h⟩

theorem encoded (t : Tickets s.src v) (bad : Bool) : SharpP (s.total bad.toNat v) := by
  apply sharp
  refine ⟨guard t bad,guard_time t bad,?_,?_⟩
  · intro w
    by_cases hw : ∃ a, s.put a = w
    · obtain ⟨x,rfl⟩ := hw
      have law : guard t bad (s.put x) = t.ok x := by
        funext z
        apply propext
        constructor
        · rintro (⟨y,e,h⟩ | ⟨no,_⟩)
          · exact s.inj e ▸ h
          · exact (no ⟨x,rfl⟩).elim
        · exact fun hz => .inl ⟨x,rfl,hz⟩
      rw [s.on_put,law]
      exact t.count x
    · have law : guard t bad w = fun z => bad = true ∧ z = [] := by
        funext z
        apply propext
        unfold guard
        exact ⟨fun h => (h.resolve_left fun ⟨x,e,_⟩ => hw ⟨x,e⟩).2,
          fun h => .inr ⟨hw,h⟩⟩
      rw [s.invalid _ _ hw,law]
      cases bad
      · exact empty_size (fun y => Bool.noConfusion y.property.1)
      · exact ⟨⟨[⟨[],rfl,rfl⟩],by simp,
          fun x => List.mem_singleton.mpr (Subtype.ext x.property.2)⟩,rfl⟩
  · obtain ⟨p,hp⟩ := t.bound
    refine ⟨p,?_⟩
    rintro w z (⟨x,rfl,h⟩ | ⟨_,_,rfl⟩)
    · exact hp x z h
    · exact Nat.zero_le _

end Tickets
#print axioms Tickets.sharp
#print axioms Tickets.encoded
end Count.Profile.Member
