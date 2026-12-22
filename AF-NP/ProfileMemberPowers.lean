import ProfileMemberDefs

/-! A word of n digits in a fixed alphabet of size d contributes d^n.
The d initial zero rows put every digit in range for the table decoder,
even on short words. The construction also works for d = 0. -/
namespace Count.Profile.Member
open TreeTime TapeBridge
variable {X : Type} {e : X → TreeTime.D} {a b : X → Nat}

theorem sub_time (ha : P e (fun x => D.num (a x))) (hb : P e (fun x => D.num (b x))) :
    P e (fun x => D.num (a x - b x)) :=
  (dropTime (l := fun x => List.replicate (a x) D.nil) ha hb).cast
    (fun _ => by rw [List.drop_replicate]; rfl)

theorem eq_time (ha : P e (fun x => D.num (a x))) (hb : P e (fun x => D.num (b x))) :
    Test e (fun x => a x = b x) := (Test.eq ha hb).congr (fun _ => D.num_inj.eq_iff)

theorem nat_bound (ha : P e (fun x => D.num (a x))) :
    ∃ p : Poly, ∀ x, a x ≤ p.val (e x).size := by
  obtain ⟨p,hp⟩ := output_bound ha
  exact ⟨p,fun x => by have h := hp x; rw [D.num_size] at h; omega⟩

private theorem all_small {l : X → List Nat} (d : Nat)
    (h : P e (fun x => D.table (l x))) : Test e (fun x => ∀ i ∈ l x, i < d) := by
  have yes := P.map l (fun _ => D.num) (fun _ i => D.bit (flag (i < d))) h
    (fun _ u _ _ hi =>
      (Test.of_bool (sub_time (P.const u (D.num d)) hi).isZero
        (fun _ => decide_eq_true_iff)).neg.congr (fun _ => by omega))
  have ok := P.map l (fun _ => D.num) (fun _ _ => D.bit true) h (fun _ u _ _ _ => P.const u _)
  refine (Test.eq yes ok).congr ?_
  intro x
  constructor
  · intro same i hi
    have eq := congrArg D.items same
    rw [D.items_list,D.items_list,List.map_inj_left] at eq
    exact (flag_iff _).mp (Key.bits.inj (eq i hi))
  · intro hx
    exact congrArg D.list (List.map_congr_left (fun i hi =>
      congrArg D.bit ((flag_iff _).mpr (hx i hi))))

private def unpack (d : Nat) (z : Bits) := (Binary.decode z).drop d
private def pack (d : Nat) (l : List Nat) := Binary.encode (List.replicate d 0 ++ l)

private theorem round_trip (d : Nat) (l : List Nat) (small : ∀ i ∈ l, i < d) :
    unpack d (pack d l) = l := by
  have good : ∀ i ∈ (List.replicate d 0 ++ l), i < (List.replicate d 0 ++ l).length := by
    intro i hi
    simp only [List.mem_append,List.mem_replicate] at hi
    rw [List.length_append,List.length_replicate]
    rcases hi with h|h
    · omega
    · have := small i h
      omega
  rw [unpack,pack,Binary.decode_encode _ good]
  simpa only [List.length_replicate] using (List.drop_left (l₁ := List.replicate d 0) (l₂ := l))

private def valid (d n : Nat) (z : Bits) :=
  pack d (unpack d z) = z ∧ (unpack d z).length = n ∧ ∀ i ∈ unpack d z, i < d

private theorem valid_time (d : Nat) (ha : P e (fun x => D.num (a x))) :
    Test (src e) (fun x => valid d (a x.1) x.2) := by
  have out := Binary.decode_time.pull Prod.snd (P.arg (src e)).snd
  have body : P (src e) (fun x => D.table (unpack d x.2)) := by
    refine (dropTime (l := fun x => (Binary.decode x.2).map D.num)
      out (P.const _ (D.num d))).cast ?_
    intro x
    rw [← List.map_drop]
    rfl
  have whole : P (src e) (fun x => D.table (List.replicate d 0 ++ unpack d x.2)) := by
    have start := P.const (src e) (D.list ((List.replicate d 0).map D.num))
    refine (start.append (b := fun x : X × Bits => (unpack d x.2).map D.num) body).cast ?_
    intro x
    rw [← List.map_append]
    rfl
  have packed := Binary.encode_time.pull _ whole
  exact (Test.same packed (P.arg (src e)).snd).and
    ((eq_time (Compare.length_time.pull _ body) (ha.pull Prod.fst (P.arg (src e)).fst)).and
      (all_small d body))

private theorem valid_count (d n : Nat) : Size {z // valid d n z} (d^n) := by
  let digits (f : Fin n → Fin d) := List.ofFn (fun i => (f i).val)
  have ok (f : Fin n → Fin d) : ∀ i ∈ digits f, i < d := by
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact (f j).isLt
  have inverse (f : Fin n → Fin d) := round_trip d _ (ok f)
  let mk (f : Fin n → Fin d) : {z // valid d n z} :=
    ⟨pack d (digits f),by rw [valid,inverse]; exact ⟨rfl,List.length_ofFn,ok f⟩⟩
  apply ((size_fin n).arr (size_fin d)).congr
  refine Iso.ofBijective mk ⟨?_,?_⟩
  · intro f g h
    have eq : digits f = digits g := by
      rw [← inverse f,← inverse g]
      exact congrArg (fun z => unpack d (Subtype.val z)) h
    exact funext fun i => Fin.ext (by
      have ei := congrArg (fun l => l[i.val]?) eq
      simpa [digits,List.getElem?_ofFn,i.isLt] using ei)
  · rintro ⟨z,round,len,small⟩
    let f (i : Fin n) : Fin d :=
      ⟨(unpack d z)[i.val]'(by omega),small _ (List.getElem_mem _)⟩
    have eq : digits f = unpack d z := List.ext_getElem
      (by dsimp only [digits]; rw [List.length_ofFn,len])
      (by intro i hi hj; dsimp only [digits]; rw [List.getElem_ofFn])
    exact ⟨f,Subtype.ext (show pack d (digits f) = z by rw [eq,round])⟩

noncomputable def Tickets.power (d : Nat) (ha : P e (fun x => D.num (a x))) :
    Tickets e (fun x => d^(a x)) where
  ok x z := valid d (a x) z
  test := valid_time d ha
  count x := valid_count d (a x)
  bound := by
    obtain ⟨p,hp⟩ := nat_bound ha
    refine ⟨(Poly.lit d + p) * Poly.lit (2*d+1),?_⟩
    rintro x z ⟨round,len,small⟩
    have good : ∀ i ∈ (List.replicate d 0 ++ unpack d z), i < 2^d := by
      intro i hi
      simp only [List.mem_append,List.mem_replicate] at hi
      apply Nat.lt_trans _ Nat.lt_two_pow_self
      exact hi.elim (fun h => by omega) (small i)
    have h := Binary.encode_bound _ d good
    rw [← show Binary.encode _ = z from round]
    rw [List.length_append,List.length_replicate,len] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hp x) _))

#print axioms Tickets.power
end Count.Profile.Member
