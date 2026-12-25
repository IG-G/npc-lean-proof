import CountSize
import TapeCompleteness
import NetVerifier

/-!
Fixed-length binary certificates for uniform networks. One bit is read per
wire in the generated order. All remaining bits must be false. The test
also checks that the original word agrees with the reconstructed certificate.
-/
namespace Count
open TreeTime

namespace WireCertificate

private def index (a : Net) (i : a.V) :=
  (a.wires.xs.map a.wkey.code).idxOf (a.wkey i)

private def read (a : Net) (z : List Bool) (i : a.V) := z[index a i]?.getD false

private def write (a : Net) (n : Nat) (s : a.V → Bool) :=
  a.wires.xs.map s ++ List.replicate (n - a.wires.xs.length) false

private theorem read_write (a : Net) (n : Nat) (s : a.V → Bool) :
    read a (write a n s) = s := by
  funext i
  have lt : index a i < (a.wires.xs.map a.wkey.code).length :=
    List.idxOf_lt_length_iff.mpr (List.mem_map.mpr ⟨i,a.wires.all i,rfl⟩)
  have e : (a.wires.xs.map a.wkey.code)[index a i] = a.wkey i := List.getElem_idxOf lt
  rw [List.getElem_map] at e
  have h : index a i < (a.wires.xs.map s).length := by simpa using lt
  unfold read write
  rw [List.getElem?_append_left h,List.getElem?_eq_getElem h,List.getElem_map]
  exact congrArg s (a.wkey.inj e)

private theorem word_inj : Function.Injective word := by
  intro u v h
  have e := congrArg D.items h
  simp only [word,D.items_list] at e
  exact (List.map_inj_right (fun x y => @Key.inj Bool Key.bits x y)).mp e

private def test (a : Net) (z : List Bool) :=
  let s := read a z
  decide (D.pair (word z) (.bit (a.check (a.certificate s))) =
    .pair (word (write a z.length s)) (.bit true))

private theorem test_iff (a : Net) (z : List Bool) :
    test a z = true ↔ z = write a z.length (read a z) ∧ a.network.Holds (read a z) := by
  have h : a.check (a.certificate (read a z)) = true ↔ a.network.Holds (read a z) := by
    rw [Net.check_iff,Net.readBack]
  simp only [test,decide_eq_true_eq,D.pair.injEq,← h]
  exact and_congr ⟨fun e => word_inj e,congrArg word⟩
    ⟨fun e => Key.bits.inj e,congrArg D.bit⟩

private theorem ofFn_inj {n : Nat} {s t : Fin n → Bool}
    (h : List.ofFn s = List.ofFn t) : s = t := by
  funext i
  have e := congrArg (fun z => z[i.val]?) h
  simpa [List.getElem?_ofFn,i.isLt] using e

private theorem ofFn_exists {n : Nat} (z : List Bool) (e : z.length = n) :
    ∃ s : Fin n → Bool, List.ofFn s = z := by
  subst n
  exact ⟨fun i => z[i.val],List.ofFn_getElem⟩

private theorem equivalence (a : Net) (n : Nat) (le : a.wires.xs.length ≤ n) :
    Nonempty (Iso (Labellings a) {z : Fin n → Bool // test a (List.ofFn z) = true}) := by
  let W := {z : Fin n → Bool // test a (List.ofFn z) = true}
  let f (z : W) : Labellings a :=
    ⟨read a (List.ofFn z.val),((test_iff a _).mp z.property).2⟩
  have canonical (z : W) : List.ofFn z.val = write a n (f z).val := by
    have h := ((test_iff a _).mp z.property).1
    rw [List.length_ofFn] at h
    exact h
  refine ⟨(Iso.ofBijective f ⟨?_,?_⟩).symm⟩
  · intro x y h
    apply Subtype.ext
    apply ofFn_inj
    rw [canonical x,canonical y,h]
  · intro s
    have len : (write a n s.val).length = n := by simp [write]; omega
    obtain ⟨z,hz⟩ := ofFn_exists _ len
    have ok : test a (List.ofFn z) = true := by
      rw [test_iff,hz,len,read_write]
      exact ⟨rfl,s.property⟩
    refine ⟨⟨z,ok⟩,Subtype.ext ?_⟩
    change read a (List.ofFn z) = s.val
    rw [hz,read_write]

variable {X : Type} {e : X → D} {a : X → Net} {z : X → List Bool}

private theorem drop_eval (n : Nat) (z : List Bool) (c : D) (hc : (word z).size ≤ c.size) :
    (List.replicate n D.nil).foldl (fun (s : D) _ => D.clip c s.snd) (word z) =
      word (z.drop n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have small := Nat.le_trans (D.projection (word z)).2 hc
    rw [List.replicate_succ,List.foldl_cons,D.clip_eq small]
    cases z with
    | nil => simpa [word] using ih [] small
    | cons b z => exact ih z small

private theorem drop_time {n : X → Nat} (hz : P e (fun x => word (z x)))
    (hn : P e (fun x => D.num (n x))) : P e (fun x => word ((z x).drop (n x))) := by
  obtain ⟨p,hp⟩ := hz
  obtain ⟨q,hq⟩ := hn
  refine ⟨.fold q p p (.snd (.snd (.snd .arg))),fun x => ?_⟩
  simp only [Prog.eval,hp,hq,D.num,D.items_list,D.snd]
  exact drop_eval _ _ _ (Nat.le_refl _)

private theorem read_time (i : ∀ x, (a x).V) (ha : P e (fun x => (a x).code))
    (hz : P e (fun x => word (z x))) (hi : P e (fun x => (a x).wkey (i x))) :
    P e (fun x => D.bit (read (a x) (z x) (i x))) := by
  have names : P e (fun x => D.list ((a x).wires.xs.map (a x).wkey.code)) := ha.fst
  have ix : P e (fun x => D.num (index (a x) (i x))) := names.idxOf hi
  refine (drop_time hz ix).fst.cast ?_
  intro x
  unfold read
  rw [← List.head?_drop]
  cases (z x).drop (index (a x) (i x)) <;> rfl

private theorem write_time (ha : P e (fun x => (a x).code))
    (hz : P e (fun x => word (z x))) :
    P e (fun x => word (write (a x) (z x).length (read (a x) (z x)))) := by
  have names : P e (fun x => D.list ((a x).wires.xs.map (a x).wkey.code)) := ha.fst
  have wires := P.map (fun x => (a x).wires.xs) (fun x => (a x).wkey.code)
    (fun x i => D.bit (read (a x) (z x) i)) names
    (fun r _ i h hi => read_time i (ha.pull r h) (hz.pull r h) hi)
  have len : P e (fun x => D.num (a x).wires.xs.length) :=
    names.length.cast (fun x => by rw [List.length_map])
  have rem := drop_time hz len
  have zeros := P.length (xs := fun x => ((z x).drop (a x).wires.xs.length).map D.bit) rem
  unfold D.num at zeros
  refine (wires.append zeros).cast ?_
  intro x
  simp only [word,write,List.map_append,List.map_map,Function.comp_def,List.map_replicate,
    D.bit,List.length_map,List.length_drop]

private theorem select (a : Net) (s : a.V → Bool) (l : List a.V) :
    l.flatMap (fun i => if s i then [a.wkey i] else []) = (l.filter s).map a.wkey.code := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : s i <;> simp [h,ih]

private theorem certificate_time (ha : P e (fun x => (a x).code))
    (hz : P e (fun x => word (z x))) :
    P e (fun x => (a x).certificate (read (a x) (z x))) := by
  refine (P.flatMap (fun x => (a x).wires.xs) (fun x => (a x).wkey.code)
    (fun x i => if read (a x) (z x) i then [(a x).wkey i] else []) ha.fst ?_).cast ?_
  · intro Y r u i h hi
    have b := read_time i (ha.pull r h) (hz.pull r h) hi
    refine (b.cond (hi.pair (P.const u .nil)) (P.const u .nil)).cast ?_
    intro y
    cases read (a (r y)) (z (r y)) (i y) <;> rfl
  · intro x
    rw [select]
    rfl

private theorem test_time (ha : P e (fun x => (a x).code))
    (hz : P e (fun x => word (z x))) : P e (fun x => D.bit (test (a x) (z x))) := by
  have verify := Net.verify a _ ha (certificate_time ha hz)
  exact (hz.pair verify).eq ((write_time ha hz).pair (P.const e (.bit true)))

private theorem size (a : List Bool → Net) (h : P word (fun w => (a w).code)) :
    ∃ p : Poly, ∀ w, (a w).wires.xs.length ≤ p.val w.length := by
  obtain ⟨g,hg⟩ := h
  refine ⟨(Poly.lit 4 * Poly.X + Poly.lit 1).subst g.bound,fun w => ?_⟩
  have wire : (a w).wires.xs.length ≤ (a w).code.fst.size := by
    have len := (a w).code.fst.items_length
    simpa only [Net.code,D.fst,Key.pack,D.items_list,List.length_map] using len
  rw [Poly.val_subst]
  have cost := g.cost_bound (word w)
  rw [hg] at cost
  exact Nat.le_trans (Nat.le_trans wire (a w).code.projection.1)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) cost)
      (g.bound.mono (Binary.word_bounds w).2))

end WireCertificate

/-- Counting network labellings is counting fixed-length binary certificates
for one uniform deterministic test on the input and the certificate. -/
theorem net_verifier (a : List Bool → Net) (h : P word (fun w => (a w).code)) :
    ∃ (p : Poly) (test : List Bool → List Bool → Bool),
      P (fun x : List Bool × List Bool => D.pair (word x.1) (word x.2))
        (fun x => D.bit (test x.1 x.2)) ∧
      ∀ w, Nonempty (Iso (Labellings (a w))
        {z : Fin (p.val w.length) → Bool // test w (List.ofFn z) = true}) := by
  obtain ⟨p,hp⟩ := WireCertificate.size a h
  let src (x : List Bool × List Bool) := D.pair (word x.1) (word x.2)
  exact ⟨p,fun w => WireCertificate.test (a w),
    WireCertificate.test_time (h.pull Prod.fst (P.arg src).fst) (P.arg src).snd,
    fun w => WireCertificate.equivalence (a w) _ (hp w)⟩

#print axioms net_verifier
end Count
