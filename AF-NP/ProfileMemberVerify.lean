import ProfileMemberSizes

/-! A single uniform verifier for genus-weighted sums. The first
component of a certificate gives R. The second contributes precisely
the prescribed multiplicity at the genus of R. -/
namespace Count.Profile.Member
open TreeTime TapeBridge Reduction

def sample {A : Type} (s : Code A) (x : A × Nat) :=
  D.pair (s.src x.1) (D.num x.2)

variable {A : Type} {s : Code A} {t : A → Target} {w : A × Nat → Nat}

private theorem issued_time (h : P s.src (fun a => Code.table.src (t a)))
    (v : Tickets (sample s) w) :
    Test (src s.src) (fun x => issued (t x.1) (fun j => v.ok (x.1,j)) x.2) := by
  let c := Code.table.prod Code.any
  let pair (y : A × Target × Bits) := (y.1,c.put y.2)
  let e (y : A × Target × Bits) := src s.src (pair y)
  have domain : Test (src s.src) (fun x => ∃ y, pair y = x) := by
    refine (c.valid.pull Prod.snd (P.arg (src s.src)).snd).congr ?_
    exact fun x => ⟨fun ⟨z,hz⟩ => ⟨(x.1,z),Prod.ext rfl hz⟩,
      fun ⟨y,hy⟩ => ⟨y.2,congrArg Prod.snd hy⟩⟩
  have input : P e (fun y => s.src y.1) := (P.arg e).fst
  have read := (Code.table.pair_time Code.any).pull Prod.snd (P.arg e).snd
  let r (y : A × Target × Bits) := y.2.1
  have fwd := forward_time.pull r read.fst
  have agrees : Test e (fun y => forward (r y) = t y.1) :=
    (Test.eq fwd (h.pull Prod.fst input)).congr (fun _ =>
      (word_inj.comp Code.printed_inj).eq_iff)
  have ok := v.test.pull (fun y => ((y.1,score (r y)),y.2.2))
    ((input.pair (score_time.pull r read.fst)).pair read.snd)
  refine (Test.image pair _ domain (agrees.and ok)).congr ?_
  rintro ⟨a,z⟩
  constructor
  · rintro ⟨⟨b,r,u⟩,eq,yes,good⟩
    obtain ⟨rfl,he⟩ := Prod.mk.inj eq
    exact ⟨r,u,he,yes,good⟩
  · rintro ⟨r,u,eq,yes,good⟩
    exact ⟨(a,r,u),Prod.ext rfl eq,yes,good⟩

private theorem issued_bound (h : P s.src (fun a => Code.table.src (t a)))
    (v : Tickets (sample s) w) :
    ∃ p : Poly, ∀ a z, issued (t a) (fun j => v.ok (a,j)) z →
      z.length ≤ p.val (s.src a).size := by
  obtain ⟨p,hp⟩ := nat_bound (degree_time.pull t h)
  obtain ⟨q,hq⟩ := v.bound
  let len := p * (Poly.lit 2 * p + Poly.lit 3)
  let rest := (Poly.X + Poly.lit 2 * p + Poly.lit 2).subst q
  refine ⟨rest + Poly.lit 2 * len + Poly.lit 1,?_⟩
  rintro a z ⟨r,u,rfl,eq,ok⟩
  have small : r.degree ≤ p.val (s.src a).size :=
    Nat.le_trans (Nat.le_of_eq (congrArg (a₁ := forward r) Target.degree eq)) (hp a)
  have bound : (printed r).length ≤ len.val (s.src a).size := by
    refine Nat.le_trans (encoded_bound r) (Nat.mul_le_mul small ?_)
    have := Nat.log2_le_self r.degree
    simp only [Poly.val]
    omega
  have tail : u.length ≤ rest.val (s.src a).size := by
    dsimp only [rest]
    rw [Poly.val_subst]
    apply Nat.le_trans (hq _ _ ok)
    apply q.mono
    have := score_bound r
    simp only [sample,D.size,D.num_size,Poly.val]
    omega
  rw [frame_len]
  exact Nat.add_le_add_right (Nat.add_le_add tail (Nat.mul_le_mul_left 2 bound)) 1

noncomputable def Tickets.totals (h : P s.src (fun a => Code.table.src (t a)))
    (v : Tickets (sample s) w) :
    Tickets s.src (fun a => tally (t a) (fun j => w (a,j))) where
  ok a := issued (t a) (fun j => v.ok (a,j))
  test := issued_time h v
  count a := size_issued _ _ _ (fun j => v.count (a,j))
  bound := issued_bound h v

#print axioms Tickets.totals
end Count.Profile.Member
