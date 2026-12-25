import ChartInput
import CoverTime
import ArithTime

/-!
One uniform tree program prints the table of a chart of any width.

`Lift.encode` takes the bound `m` on the part numbers as a parameter and
sets the white length to `100 m`. Here `m` is part of the input record,
next to the anchor key, so the program prints the table for every `m`
that the program itself computes. The lemmas below use the chart only
through `C`, `backE`, `h` and `L`, and `white` is the one place where
the width is read; everything else is the printer of the construction.

Two instances follow. `PrintTime` takes the width to be the number of
sites, which is the width of the construction, and `print_scaled` takes
it to be `(3 m) ^ s` for a fixed `s`, which is the rescaling of Section 8
of the decision paper. There is one printer and one proof for both.

Black points have tags 0,1,2. Green and white paths have tags 3,4,5 and
6,7,8. Every point is stored as the site key, tag and zero-based offset.
Only the forward columns of H and J are used. Walking backwards on the
physical cycle first applies the inverse of E and then C.
-/
namespace TreeTime
open Lift

/-- A chart input together with the bound `m` on the part numbers. -/
structure Wide where
  base : ChartInput
  m : Nat
  pos : 0 < m

namespace Wide

abbrev I (z : Wide) : Type := z.base.I
abbrev k (z : Wide) : Key z.I := z.base.k
abbrev l (z : Wide) : Cover z.I := z.base.l
abbrev H (z : Wide) : Perm z.I := z.base.H
abbrev J (z : Wide) : Perm z.I := z.base.J
abbrev parts (z : Wide) : z.I → Nat := z.base.parts
abbrev a (z : Wide) : z.I := z.base.a
abbrev full (z : Wide) : Full (fun i => z.H.f (z.J.f i)) := z.base.full

/-- The record of `ChartInput.code`, with the width beside the anchor. -/
def code (z : Wide) :=
  D.pair (D.pair (z.k z.a) (D.num z.m)) (z.k.tab z.l.xs (fun i =>
    .pair (z.k (z.H.f i)) (.pair (z.k (z.J.f i)) (.num (z.parts i)))))

def chart (z : Wide) := Lift.encode z.H z.J z.parts z.m z.pos

noncomputable def target (z : Wide) : Reduction.Target := by
  classical
  exact ⟨(z.chart.cover z.l).xs.length,
    List.length_pos_of_mem ((z.chart.cover z.l).all (.A z.a)),
    z.chart.output z.l z.a z.full⟩

/-- The printed target does not depend on which decidable equality is used
to search the orbit, so any instance may be supplied when reasoning. -/
theorem target_eq (z : Wide) (d : DecidableEq z.I) :
    z.target = ⟨(z.chart.cover z.l).xs.length,
      List.length_pos_of_mem ((z.chart.cover z.l).all (.A z.a)),
      @Lift.Chart.output z.I d z.chart z.l z.a z.full⟩ := by
  let T (dd : DecidableEq z.I) : Reduction.Target :=
    ⟨(z.chart.cover z.l).xs.length,
      List.length_pos_of_mem ((z.chart.cover z.l).all (.A z.a)),
      @Lift.Chart.output z.I dd z.chart z.l z.a z.full⟩
  exact congrArg T (Subsingleton.elim _ _)

private def tag {z : Wide} : Point z.chart → Nat
  | .A .. => 0
  | .D .. => 1
  | .Z .. => 2
  | .GA .. => 3
  | .GD .. => 4
  | .GZ .. => 5
  | .FA .. => 6
  | .FD .. => 7
  | .FZ .. => 8

private def offset {z : Wide} : Point z.chart → Nat
  | .GA _ k _ | .GD _ k _ | .GZ _ k _ | .FA _ k _ | .FD _ k _ | .FZ _ k _ => k
  | _ => 0

private def cell (i : D) (t n : Nat) := D.pair i (.pair (.num t) (.num n))

private def row (z : Wide) (p : Point z.chart) :=
  cell (z.k (z.chart.label p)) (tag p) (offset p)

private theorem row_inj (z : Wide) : Function.Injective z.row := by
  intro a b h
  have lab := z.k.inj (D.pair.inj h).1
  have same := D.num_inj (D.pair.inj (D.pair.inj h).2).1
  have idx := D.num_inj (D.pair.inj (D.pair.inj h).2).2
  cases a <;> cases b <;> simp [tag] at same
  all_goals
    simp only [Chart.label] at lab
    cases lab
    first | rfl | (simp only [offset] at idx; cases idx; rfl)

private def goC (i j : D) (h t k : Nat) : D :=
  if t = 0 then cell i 3 0 else
  if t = 1 then cell i 4 0 else
  if t = 2 then cell i 5 0 else
  if t = 3 then (if k+1 = h then cell i 1 0 else cell i 3 (k+1)) else
  if t = 4 then (if k+1 = h then cell i 2 0 else cell i 4 (k+1)) else
  if t = 5 then (if k = h then cell j 0 0 else cell i 5 (k+1)) else
  cell i t k

private def goBack (i j : D) (L t k : Nat) : D :=
  if t = 0 then cell i 6 (L-1) else
  if t = 1 then cell i 7 (L-1) else
  if t = 2 then cell j 8 (L-1) else
  if t = 6 then (if k = 0 then cell i 0 0 else cell i 6 (k-1)) else
  if t = 7 then (if k = 0 then cell i 1 0 else cell i 7 (k-1)) else
  if t = 8 then (if k = 0 then cell i 2 0 else cell i 8 (k-1)) else
  cell i t k

private theorem row_C (z : Wide) (p : Point z.chart) :
    let i := z.chart.label p
    goC (z.k i) (z.k (z.J.f i)) (z.chart.h i) (tag p) (offset p) =
      z.row (z.chart.C p) := by
  cases p with
  | GA i k b | GD i k b =>
    by_cases q : k+1 < z.chart.h i
    · simp [Chart.C, tag, offset, Chart.label, goC, q, Nat.ne_of_lt q]; rfl
    · simp [Chart.C, tag, offset, Chart.label, goC, show k+1 = z.chart.h i by omega]; rfl
  | GZ i k b =>
    by_cases q : k < z.chart.h i
    · simp [Chart.C, tag, offset, Chart.label, goC, q, Nat.ne_of_lt q]; rfl
    · simp [Chart.C, tag, offset, Chart.label, goC, show k = z.chart.h i by omega]; rfl
  | _ => rfl

private theorem row_backE (z : Wide) (p : Point z.chart) :
    let i := z.chart.label p
    goBack (z.k i) (z.k (z.H.f i)) z.chart.L (tag p) (offset p) =
      z.row (z.chart.backE p) := by
  cases p with
  | FA i k b | FD i k b | FZ i k b => cases k <;> rfl
  | _ => rfl

variable {X : Type} {e : X → D}

private theorem choose {m n : X → Nat} {a b : X → D}
    (h : P e (fun x => D.num (m x))) (k : P e (fun x => D.num (n x)))
    (yes : P e a) (no : P e b) :
    P e (fun x => if m x = n x then a x else b x) := by
  refine ((h.eq k).cond yes no).cast ?_
  intro x
  by_cases eq : m x = n x
  · simp [eq]
  · have ne : D.num (m x) ≠ D.num (n x) := fun q => eq (D.num_inj q)
    simp [eq,ne]

private theorem mkCell {i : X → D} {t n : X → Nat}
    (a : P e i) (b : P e (fun x => D.num (t x))) (c : P e (fun x => D.num (n x))) :
    P e (fun x => cell (i x) (t x) (n x)) :=
  a.pair (b.pair c)

private theorem buildC {i j : X → D} {h t k : X → Nat}
    (pi : P e i) (pj : P e j) (ph : P e (fun x => D.num (h x)))
    (pt : P e (fun x => D.num (t x))) (pk : P e (fun x => D.num (k x))) :
    P e (fun x => goC (i x) (j x) (h x) (t x) (k x)) :=
  choose pt (P.num 0) (mkCell pi (P.num 3) (P.num 0)) <|
  choose pt (P.num 1) (mkCell pi (P.num 4) (P.num 0)) <|
  choose pt (P.num 2) (mkCell pi (P.num 5) (P.num 0)) <|
  choose pt (P.num 3)
    (choose pk.succ ph (mkCell pi (P.num 1) (P.num 0)) (mkCell pi (P.num 3) pk.succ)) <|
  choose pt (P.num 4)
    (choose pk.succ ph (mkCell pi (P.num 2) (P.num 0)) (mkCell pi (P.num 4) pk.succ)) <|
  choose pt (P.num 5)
    (choose pk ph (mkCell pj (P.num 0) (P.num 0)) (mkCell pi (P.num 5) pk.succ))
    (mkCell pi pt pk)

private theorem buildBack {i j : X → D} {L t k : X → Nat}
    (pi : P e i) (pj : P e j) (pl : P e (fun x => D.num (L x)))
    (pt : P e (fun x => D.num (t x))) (pk : P e (fun x => D.num (k x))) :
    P e (fun x => goBack (i x) (j x) (L x) (t x) (k x)) :=
  choose pt (P.num 0) (mkCell pi (P.num 6) pl.pred) <|
  choose pt (P.num 1) (mkCell pi (P.num 7) pl.pred) <|
  choose pt (P.num 2) (mkCell pj (P.num 8) pl.pred) <|
  choose pt (P.num 6)
    (choose pk (P.num 0) (mkCell pi (P.num 0) (P.num 0)) (mkCell pi (P.num 6) pk.pred)) <|
  choose pt (P.num 7)
    (choose pk (P.num 0) (mkCell pi (P.num 1) (P.num 0)) (mkCell pi (P.num 7) pk.pred)) <|
  choose pt (P.num 8)
    (choose pk (P.num 0) (mkCell pi (P.num 2) (P.num 0)) (mkCell pi (P.num 8) pk.pred))
    (mkCell pi pt pk)

private theorem plus {m n : X → Nat}
    (h : P e (fun x => D.num (m x))) (k : P e (fun x => D.num (n x))) :
    P e (fun x => D.num (m x + n x)) := by
  unfold D.num at h k ⊢
  exact (h.append k).cast (fun x => by rw [List.replicate_append_replicate])

private theorem scale (c : Nat) {m : X → Nat} (h : P e (fun x => D.num (m x))) :
    P e (fun x => D.num (c * m x)) := by
  induction c with
  | zero => simpa only [Nat.zero_mul] using (P.num (e := e) 0)
  | succ c ih => simpa only [Nat.succ_mul] using plus ih h

private def record (z : Wide) (i : z.I) :=
  D.pair (z.k (z.H.f i)) (.pair (z.k (z.J.f i)) (.num (z.parts i)))

private theorem sites (z : X → Wide) (h : P e (fun x => (z x).code)) :
    P e (fun x => (z x).k.pack (z x).l.xs) :=
  P.keys (fun x => (z x).k) (fun x => (z x).l) (fun x => (z x).record) h.snd

private theorem get (z : X → Wide) (h : P e (fun x => (z x).code))
    (i : ∀ x, (z x).I) (hi : P e (fun x => (z x).k (i x))) :
    P e (fun x => (z x).record (i x)) :=
  P.lookup (fun x => (z x).k) (fun x => (z x).l) (fun x => (z x).record) i h.snd hi

-- The only change from `PrintTime`: the width is read from the input
-- record instead of being the number of sites.
private theorem white (z : X → Wide) (h : P e (fun x => (z x).code)) :
    P e (fun x => D.num (z x).chart.L) :=
  scale 100 h.fst.snd

private theorem green (z : X → Wide) (h : P e (fun x => (z x).code))
    (i : ∀ x, (z x).I) (hi : P e (fun x => (z x).k (i x))) :
    P e (fun x => D.num ((z x).chart.h (i x))) :=
  plus (white z h) (scale 4 (m := fun x => (z x).parts (i x)) (get z h i hi).snd.snd)

private theorem followC (z : X → Wide) (h : P e (fun x => (z x).code))
    (p : ∀ x, Point (z x).chart) (hp : P e (fun x => (z x).row (p x))) :
    P e (fun x => (z x).row ((z x).chart.C (p x))) := by
  let i (x : X) := (z x).chart.label (p x)
  exact (buildC (i := fun x => (z x).k (i x)) (j := fun x => (z x).k ((z x).J.f (i x)))
    (t := fun x => tag (p x)) (k := fun x => offset (p x))
    hp.fst (get z h i hp.fst).snd.fst (green z h i hp.fst) hp.snd.fst hp.snd.snd).cast
    (fun x => row_C (z x) (p x))

private theorem followX (z : X → Wide) (h : P e (fun x => (z x).code))
    (p : ∀ x, Point (z x).chart) (hp : P e (fun x => (z x).row (p x))) :
    P e (fun x => (z x).row ((z x).chart.X.g (p x))) := by
  let i (x : X) := (z x).chart.label (p x)
  apply followC z h (fun x => (z x).chart.backE (p x))
  exact (buildBack (i := fun x => (z x).k (i x)) (j := fun x => (z x).k ((z x).H.f (i x)))
    (t := fun x => tag (p x)) (k := fun x => offset (p x))
    hp.fst (get z h i hp.fst).fst (white z h) hp.snd.fst hp.snd.snd).cast
    (fun x => row_backE (z x) (p x))

private theorem path {i : X → D} {n : X → Nat} (t : Nat)
    (hi : P e i) (hn : P e (fun x => D.num (n x))) :
    P e (fun x => D.list (List.ofFn (fun k : Fin (n x) => cell (i x) t k.val))) := by
  refine (P.map (fun x => (Cover.fin (n x)).xs) (fun x => (Key.fin (n x)).code)
    (fun x k => cell (i x) t k.val) hn.range ?_).cast ?_
  · intro Y r u k he hk
    exact mkCell (hi.pull r he) (P.num t) (n := fun y => (k y).val) hk
  · intro x
    simp only [Cover.fin,List.map_ofFn]
    rfl

private theorem cells (z : X → Wide) (h : P e (fun x => (z x).code))
    (i : ∀ x, (z x).I) (hi : P e (fun x => (z x).k (i x))) :
    P e (fun x => D.list (((z x).chart.block (i x)).map (z x).row)) := by
  have g := green z h i hi
  have w := white z h
  have paths := (path 3 hi g).append ((path 4 hi g).append ((path 5 hi g.succ).append
    ((path 6 hi w).append ((path 7 hi w).append (path 8 hi w)))))
  simp only [Chart.block, List.map_cons, List.map_append, List.map_ofFn, D.list]
  exact (mkCell hi (P.num 0) (P.num 0)).pair ((mkCell hi (P.num 1) (P.num 0)).pair
    ((mkCell hi (P.num 2) (P.num 0)).pair paths))

private def points (z : Wide) := (z.chart.cover z.l).xs

private theorem expanded (z : X → Wide) (h : P e (fun x => (z x).code)) :
    P e (fun x => D.list ((z x).points.map (z x).row)) := by
  simp only [points, Chart.cover, List.map_flatMap]
  refine P.flatMap (fun x => (z x).l.xs) (fun x => (z x).k.code)
    (fun x i => ((z x).chart.block i).map (z x).row) (sites z h) ?_
  intro Y r u i he hi
  exact cells (z ∘ r) (h.pull r he) i hi

private def start (z : Wide) := z.chart.X.g (.A z.a)

private theorem power (z : Wide) (j : Nat) :
    (List.replicate j D.nil).foldl (fun s _ => z.chart.X.g s) z.start =
      Cover.walk z.chart.X z.start j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ',List.foldl_append,ih]
    rfl

-- The list of all chart points bounds every state of the orbit walk.
private theorem walk (z : X → Wide) (h : P e (fun x => (z x).code))
    {j : X → Nat} (hj : P e (fun x => D.num (j x))) :
    P e (fun x => (z x).row (Cover.walk (z x).chart.X (z x).start (j x))) := by
  have startCode := followX z h (fun x => .A (z x).a) (mkCell h.fst.fst (P.num 0) (P.num 0))
  refine (P.fold (fun x => List.replicate (j x) D.nil) (fun _ => id)
    (fun x => (z x).row) (fun x => (z x).start) (fun x s _ => (z x).chart.X.g s)
    ?_ startCode (expanded z h) ?_ ?_).cast ?_
  · simpa only [List.map_id, D.num] using hj
  · intro x s
    exact D.mem_size (List.mem_map.mpr ⟨s, ((z x).chart.cover (z x).l).all s, rfl⟩)
  · intro Y r u _ s he _ hs
    exact followX (z ∘ r) (h.pull r he) s hs
  · intro x
    rw [power]

private def order (z : Wide) :=
  List.ofFn ((z.chart.cover z.l).orbitPoint z.chart.X z.start)

private theorem indices (z : X → Wide) (h : P e (fun x => (z x).code)) :
    P e (fun x => (Key.fin (z x).points.length).pack (Cover.fin (z x).points.length).xs) := by
  have n := (expanded z h).length
  simp only [List.length_map] at n
  exact n.range

private theorem ordered (z : X → Wide) (h : P e (fun x => (z x).code)) :
    P e (fun x => D.list ((z x).order.map (z x).row)) := by
  refine (P.map (fun x => (Cover.fin (z x).points.length).xs)
    (fun x => (Key.fin (z x).points.length).code)
    (fun x i => (z x).row (Cover.walk (z x).chart.X (z x).start i.val))
    (indices z h) ?_).cast ?_
  · intro Y r u i he hi
    exact walk (z ∘ r) (h.pull r he) (j := fun y => (i y).val) hi
  · intro x
    simp only [Cover.fin, List.map_ofFn, order]
    rfl

private theorem print (z : X → Wide) (h : P e (fun x => (z x).code)) :
    P e (fun x => D.table (Reduction.tableEntries (z x).target)) := by
  classical
  refine (P.map (fun x => (Cover.fin (z x).points.length).xs)
    (fun x => (Key.fin (z x).points.length).code)
    (fun x i => D.num ((z x).target.table.f i).val) (indices z h) ?_).cast ?_
  · intro Y r u i he hi
    let p (y : Y) := Cover.walk (z (r y)).chart.X (z (r y)).start (i y).val
    have hh := h.pull r he
    have pos := walk (z ∘ r) hh (j := fun y => (i y).val) hi
    have image := followC (z ∘ r) hh p pos
    refine (((ordered z h).pull r he).idxOf image).cast ?_
    intro y
    let a := z (r y)
    let k : Key (Point a.chart) := ⟨a.row, a.row_inj⟩
    exact congrArg D.num (k.idxOf_map a.order (a.chart.C (p y)))
  · intro x
    simp only [Cover.fin, List.map_ofFn, D.table, Key.pack, Reduction.tableEntries]
    rfl

end Wide

/-- Uniform physical numbering and table construction at a width that the
program computes, independent of any solution. -/
theorem print_wide {X : Type} {e : X → D} (z : X → Wide)
    (hz : P e (fun x => (z x).base.code)) (hm : P e (fun x => D.num (z x).m)) :
    P e (fun x => D.table (Reduction.tableEntries (z x).target)) :=
  Wide.print z ((hz.fst.pair hm).pair hz.snd)

namespace ChartInput

/-- The rescaled width of Section 8: the bound on the part numbers raised
from the number `m` of sites to `(3 m) ^ s`. -/
def widen (z : ChartInput) (s : Nat) : Wide :=
  ⟨z, (3 * z.l.xs.length) ^ s, Nat.pow_pos (by have := z.pos; omega)⟩

end ChartInput

/-- For each fixed `s`, one uniform program prints the rescaled table. -/
theorem print_scaled {X : Type} {e : X → D} (s : Nat) (z : X → ChartInput)
    (h : P e (fun x => (z x).code)) :
    P e (fun x => D.table (Reduction.tableEntries ((z x).widen s).target)) := by
  have b := P.keys (fun x => (z x).k) (fun x => (z x).l)
    (fun x i => D.pair ((z x).k ((z x).H.f i))
      (.pair ((z x).k ((z x).J.f i)) (.num ((z x).parts i)))) h.snd
  unfold Key.pack at b
  have len := b.length
  simp only [List.length_map] at len
  exact print_wide (fun x => (z x).widen s) h ((P.scale 3 len).pow s)

#print axioms Wide.target_eq
#print axioms print_wide
#print axioms print_scaled
end TreeTime
