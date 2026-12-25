import CompareClasses
import CompareSelect
import CompareTest
import CompareVotes

/-!
A second definition of each comparison class. A polynomial-time test
reads p(n)+1 bits. Equality asks for exactly half of all bit strings to
pass. Strict majority asks for more than half, with ties rejected.
-/
namespace Count.Compare
open TreeTime TapeBridge

def HalfTest (r : Relation) (L : Language) : Prop :=
  ∃ (p : Poly) (test : Bits → Bits → Bool), TestTime test ∧
    ∀ w : Bits, L w ↔
      r (card (Accepting test w (p.val w.length + 1))) (2^p.val w.length)

private theorem vote_time {t : Bits → Bits → Bool} (h : TestTime t) : TestTime (vote t) := by
  let e (x : Bits × Bits) := D.pair (word x.1) (word x.2)
  have tail : P e (fun x => word x.2.tail) :=
    (P.arg e).snd.snd.cast (fun x => by rcases x with ⟨_,_ | _⟩ <;> rfl)
  have head : P e (fun x => D.bit (x.2.headD false)) :=
    (P.arg e).snd.fst.cast (fun x => by rcases x with ⟨_,_ | _⟩ <;> rfl)
  have side (b : Bool) : P e (fun x => D.bit (t (b :: x.1) x.2.tail)) :=
    P.pull h (fun x : Bits × Bits => (b :: x.1,x.2.tail))
      (((prefix_time b).pull Prod.fst (P.arg e).fst).pair tail)
  refine (head.cond (side true).bitNot (side false)).cast ?_
  intro x
  unfold vote
  split <;> rfl

/-- Count both sides with one test and the same number of tail bits.
Adding the second count back cancels the complemented branch. -/
theorem half_identity {f g : FunctionOnWords} (hf : SharpP f) (hg : SharpP g) :
    ∃ (p : Poly) (test : Bits → Bits → Bool), TestTime test ∧
      ∀ w : Bits, card (Accepting test w (p.val w.length + 1)) + g w =
        f w + 2^p.val w.length := by
  obtain ⟨h,hh,lo,hi⟩ := select_sharp hf hg
  obtain ⟨a,gen,count⟩ := hh.network
  obtain ⟨p,t,time,inv⟩ := net_verifier a gen
  have read (x : Bits) : card (Accepting t x (p.val x.length)) = h x := by
    obtain ⟨e⟩ := inv x
    exact ((count x).congr e).eq
  refine ⟨(Poly.X + .lit 1).subst p,vote t,vote_time time,fun w => ?_⟩
  rw [Poly.val_subst,← hi,← lo,← read,← read]
  exact vote_count t w (p.val (w.length+1))

private theorem by_counts {r : Relation} {L : Language} (h : HalfTest r L) :
    ByCounts r L := by
  obtain ⟨p,t,time,ok⟩ := h
  refine ⟨_,_,test_sharp time (p + .lit 1),powers_sharp p,fun w => ?_⟩
  rw [Poly.val_add]
  exact ok w

theorem ceqp_iff_half (L : Language) : CEqP L ↔ HalfTest Eq L := by
  rw [ceqp_counts]
  refine ⟨?_,by_counts⟩
  rintro ⟨f,g,hf,hg,ok⟩
  obtain ⟨p,t,time,e⟩ := half_identity hf hg
  refine ⟨p,t,time,fun w => ?_⟩
  have eq := e w
  rw [ok]
  omega

theorem pp_iff_majority (L : Language) : PP L ↔ HalfTest (· > ·) L := by
  rw [pp_counts]
  refine ⟨?_,by_counts⟩
  rintro ⟨f,g,hf,hg,ok⟩
  obtain ⟨p,t,time,e⟩ := half_identity hf hg
  refine ⟨p,t,time,fun w => ?_⟩
  have eq := e w
  rw [ok]
  omega

#print axioms half_identity
#print axioms ceqp_iff_half
#print axioms pp_iff_majority
end Count.Compare
