import DegreeBase

/-!
Generate the padded table from two chart codes. The three consecutive
blocks retain the first chart, join the two new sites and copy the
second chart's part labels in the order of its cover.
-/
namespace Count.Pad
open TreeTime

private def data (z : ChartInput) (i : z.I) :=
  D.pair (z.k (z.H.f i)) (.pair (z.k (z.J.f i)) (.num (z.parts i)))

private def source (z : ChartInput) (i : z.I) := D.pair (z.k i) (data z i)

private noncomputable def entry (z y : ChartInput) (rev : Bool) (i : Domain z y) :=
  D.pair (key z y i) (.pair (key z y (PH z y i))
    (.pair (key z y (PJ z y i)) (.num (parts z y rev i))))

variable {X : Type} {e : X → D} (z y : X → ChartInput) (rev : Bool)

private theorem length_time (hz : P e (fun x => (z x).code)) :
    P e (fun x => D.num (z x).l.xs.length) :=
  (P.length (xs := fun x => (z x).l.xs.map (source (z x))) hz.snd).cast
    (fun _ => by rw [List.length_map])

private theorem next_time (i : ∀ x, (z x).I) (hz : P e (fun x => (z x).code))
    (hi : P e (fun x => (z x).k (i x))) :
    P e (fun x => (z x).k ((z x).H.f (i x))) :=
  (P.lookup (fun x => (z x).k) (fun x => (z x).l) (fun x => data (z x)) i hz.snd hi).fst

private theorem odd_time (hy : P e (fun x => (y x).code)) :
    P e (fun x => D.bit (odd (y x))) := by
  have law (n : Nat) :
      (List.replicate n D.nil).foldl (fun s _ => !s) false = decide (n % 2 = 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ',List.foldl_append,ih,List.foldl_cons,List.foldl_nil]
      by_cases h : n % 2 = 1
      · simp [h,show (n+1)%2 ≠ 1 by omega]
      · simp [h,show (n+1)%2 = 1 by omega]
  let l (x : X) := List.replicate (y x).l.xs.length D.nil
  have code : P e (fun x => D.list ((l x).map id)) :=
    (length_time y hy).cast (fun _ => by rw [List.map_id]; rfl)
  refine (P.fold l (fun _ => id) (fun _ => D.bit) (fun _ => false)
    (fun _ s _ => !s) code (P.const e _) (P.const e (.bit true)) ?_
    (fun _ _ _ _ _ _ hs => hs.invBit)).cast (fun x => congrArg D.bit (law _))
  intro _ s
  cases s <;> decide

private theorem old_time (i : ∀ x, (z x).I) (hu : P e (fun x => (z x).k (u (z x))))
    (ny : P e (fun x => D.num (y x).l.xs.length))
    (hi : P e (fun x => source (z x) (i x))) :
    P e (fun x => entry (z x) (y x) rev (.inl (i x))) := by
  have shift : P e (fun x => D.num (if rev then (y x).l.xs.length else 0)) := by
    cases rev
    · exact P.const e _
    · exact ny
  have divert := hi.fst.eq hu
  have start := P.const e (D.pair (.bit true) (.pair (.bit false) (.bit false)))
  have H := divert.cond start (hi.snd.fst.tagged false)
  have J := divert.cond start (hi.snd.snd.fst.tagged false)
  have label := plus shift (b := fun x => (z x).parts (i x)) hi.snd.snd.snd
  refine ((hi.fst.tagged false).pair (H.pair (J.pair label))).cast ?_
  intro x
  have eq := (z x).k.inj.eq_iff (a := i x) (b := u (z x))
  simp only [source,data,D.fst,D.snd,entry,PH,PJ,route,parts]
  by_cases h : i x = u (z x)
  · simp only [h,decide_true,↓reduceIte]
    rfl
  · simp only [h,mt eq.mp h,decide_false,Bool.false_eq_true,↓reduceIte]
    rfl

private theorem join_time (b : Bool) (nz : P e (fun x => D.num (z x).l.xs.length))
    (ny : P e (fun x => D.num (y x).l.xs.length))
    (hy : P e (fun x => D.bit (odd (y x)))) :
    P e (fun x => entry (z x) (y x) rev (.inr (.inl b))) := by
  have via := P.const e (D.pair (.bit true) (.pair (.bit false) (.bit true)))
  have first := P.const e (D.pair (.bit true) (.pair (.bit true) (.num 0)))
  have H := (P.const e (D.bit (decide (b = false)))).cond via first
  have J := ((P.const e (D.bit b)).eq hy).cond via first
  have here := P.const e (D.pair (.bit true) (.pair (.bit false) (.bit b)))
  refine (here.pair (H.pair (J.pair (plus nz ny)))).cast ?_
  intro x
  unfold entry PH PJ
  rw [route,route]
  cases b <;> cases odd (y x) <;> rfl

private theorem copy_time (i : ∀ x, Fin (y x).l.xs.length)
    (hv : P e (fun x => (z x).k (v (z x))))
    (nz : P e (fun x => D.num (z x).l.xs.length))
    (ny : P e (fun x => D.num (y x).l.xs.length))
    (hy : P e (fun x => (y x).code)) (hi : P e (fun x => D.num (i x).val)) :
    P e (fun x => entry (z x) (y x) rev (.inr (.inr (i x)))) := by
  have shift : P e (fun x => D.num (if rev then 0 else (z x).l.xs.length)) := by
    cases rev
    · exact nz
    · exact P.const e _
  have row : P e (fun x => source (y x) ((y x).l.xs.get (i x))) := by
    refine (P.read (xs := fun x => (y x).l.xs.map (source (y x))) hy.snd hi ?_).cast ?_
    · intro x
      rw [List.length_map]
      exact (i x).isLt
    · intro x
      rw [List.getElem_map]
      rfl
  have label := plus shift (b := fun x => (y x).parts ((y x).l.xs.get (i x))) row.snd.snd.snd
  have here := (hi.tagged true).tagged true
  have next := (hi.succ.eq ny).cond (hv.tagged false) ((hi.succ.tagged true).tagged true)
  refine (here.pair (next.pair (next.pair label))).cast ?_
  intro x
  simp only [entry,PH,PJ,route,parts,decide_eq_true_eq,D.num_inj.eq_iff]
  by_cases lt : (i x).val + 1 < (y x).l.xs.length
  · rw [ite_eq_right (Nat.ne_of_lt lt),dite_eq_left lt]
    rfl
  · have eq : (i x).val + 1 = (y x).l.xs.length := by have := (i x).isLt; omega
    rw [ite_eq_left eq,dite_eq_right lt]
    rfl

/-- The source chart need only provide its table and anchor. The time
proof is independent of the conditions used for count preservation. -/
theorem pad_time (hz : P e (fun x => (z x).code)) (hy : P e (fun x => (y x).code)) :
    P e (fun x => raw (z x) (y x) rev) := by
  have nz := length_time z hz
  have ny := length_time y hy
  have hu := next_time z (fun x => (z x).a) hz hz.fst
  have hv := next_time z (fun x => u (z x)) hz hu
  refine (hz.fst.tagged false).pair ?_
  change P e (fun x => D.list ((cover (z x) (y x)).xs.map (entry (z x) (y x) rev)))
  simp only [cover,GraphSAT.combine,List.map_append,List.map_map,Function.comp_def]
  apply P.append
  · apply P.map (fun x => (z x).l.xs) (fun x => source (z x)) _ hz.snd
    intro Y r d i hd hi
    exact old_time (z ∘ r) (y ∘ r) rev i (hu.pull r hd) (ny.pull r hd) hi
  apply P.append
  · have two (b : Bool) := join_time z y rev b nz ny (odd_time y hy)
    exact (two false).pair ((two true).pair (P.const e .nil))
  · apply P.map (fun x => (Lift.Cover.fin (y x).l.xs.length).xs)
      (fun x => (Key.fin (y x).l.xs.length).code) _ ny.range
    intro Y r d i hd hi
    exact copy_time (z ∘ r) (y ∘ r) rev i (hv.pull r hd) (nz.pull r hd)
      (ny.pull r hd) (hy.pull r hd) hi

#print axioms pad_time
end Count.Pad
