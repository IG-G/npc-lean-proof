import ProfileMemberPowers
import ProfileTimeCycles
import ProfileTimeArithmetic

/-! A certificate contains a canonical permutation R. Compute the unique
target C = R² X R, and the genus from C and R³. No solution promise on
the input word or on the certificate is needed. -/
namespace Count.Profile.Member
open TreeTime TapeBridge Reduction Lift

private noncomputable def predecessor (n : Nat) : Perm (Fin n) := by
  have inj : Function.Injective (physical (n := n)) := by
    intro i j h
    apply Fin.ext
    have eq := congrArg Fin.val h
    simp only [physical] at eq
    split at eq <;> split at eq <;> omega
  exact GraphSlots.asPerm physical ⟨inj,Completion.onto _ (Cover.fin n).all inj⟩

noncomputable def forward (r : Target) : Target :=
  ⟨r.degree,r.positive,r.table.comp (r.table.comp ((predecessor _).comp r.table))⟩

noncomputable def score (r : Target) := genus (forward r).table r.table

theorem score_bound (r : Target) : score r ≤ r.degree := by
  unfold score genus
  change (r.degree+1-_-_)/2 ≤ r.degree
  omega

def raw (t : Target) (x : Fibre t) : Target := ⟨t.degree,t.positive,x.val⟩

theorem raw_inj (t : Target) : Function.Injective (raw t) := by
  intro x y h
  apply Subtype.ext
  exact eq_of_heq (Target.mk.inj h).2

theorem forward_raw (t : Target) (x : Fibre t) : forward (raw t x) = t := by
  have eq : (forward (raw t x)).table = t.table :=
    Perm.ext (fun i => (x.property i).symm)
  exact congrArg (Target.mk t.degree t.positive) eq

theorem score_raw (t : Target) (x : Fibre t) : score (raw t x) = genus t.table x.val := by
  have eq : (forward (raw t x)).table = t.table :=
    Perm.ext (fun i => (x.property i).symm)
  exact congrArg (fun c => genus c x.val) eq

theorem raw_surj {t r : Target} (e : forward r = t) : ∃ x : Fibre t, raw t x = r := by
  subst t
  exact ⟨⟨r.table,fun _ => rfl⟩,rfl⟩

theorem rows_time : P Code.table.src (fun t => D.table (tableEntries t)) := by
  refine (Binary.decode_time.pull printed (P.arg Code.table.src)).cast ?_
  intro t
  rw [printed,Binary.decode_encode]
  intro i hi
  rw [tableEntries_length]
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  exact (t.table.f j).isLt

theorem degree_time : P Code.table.src (fun t => D.num t.degree) :=
  (Compare.length_time.pull tableEntries rows_time).cast
    (fun t => congrArg D.num (tableEntries_length t))

variable {X : Type} {e : X → TreeTime.D} {t : X → Target}
  {i : ∀ x, Fin (t x).degree}

private theorem lookup_time (h : P e (fun x => Code.table.src (t x)))
    (hi : P e (fun x => D.num (i x).val)) :
    P e (fun x => D.num ((t x).table.f (i x)).val) := by
  have rows := rows_time.pull t h
  refine (dropTime (l := fun x => (tableEntries (t x)).map D.num) rows hi).fst.cast ?_
  intro x
  have hd : (((tableEntries (t x)).map D.num).drop (i x).val).head? =
      some (D.num ((t x).table.f (i x)).val) := by
    simp [List.head?_drop,tableEntries,(i x).isLt]
  cases he : ((tableEntries (t x)).map D.num).drop (i x).val with
  | nil => simp [he] at hd
  | cons _ _ => rw [he] at hd; exact Option.some.inj hd

private theorem physical_time (h : P e (fun x => Code.table.src (t x)))
    (hi : P e (fun x => D.num (i x).val)) :
    P e (fun x => D.num (physical (i x)).val) := by
  have one := P.const e (D.num 1)
  refine (hi.isZero.cond (minus (degree_time.pull t h) one) (minus hi one)).cast ?_
  intro x
  simp only [physical,decide_eq_true_eq]
  split <;> rfl

theorem forward_time : P Code.table.src (fun r => Code.table.src (forward r)) := by
  let l (r : Target) := (Cover.fin r.degree).xs
  let k (r : Target) := (Key.fin r.degree).code
  have h := P.map l k (fun r i => D.num ((forward r).table.f i).val) degree_time.range
    (fun r _ i hr hi => by
      have first := lookup_time (i := i) hr hi
      have x := physical_time hr first
      have rr := lookup_time hr (lookup_time hr x)
      exact rr)
  apply Binary.encode_time.pull (fun r => tableEntries (forward r))
  refine h.cast ?_
  intro r
  change D.list _ = D.list ((tableEntries (forward r)).map D.num)
  simp only [l,Cover.fin,List.map_ofFn,tableEntries]
  rfl

private def items (t : Target) : Space :=
  ⟨Fin t.degree,Key.fin t.degree,Cover.fin t.degree⟩

private theorem count_time :
    P Code.table.src (fun t => D.num (Completion.cycles t.table.f (Cover.fin t.degree).xs)) := by
  refine P.cycles items (fun t => t.table.f) (fun t => t.table.inj) degree_time.range ?_
  exact P.tab (fun t : Target => Key.fin t.degree) (fun t => Cover.fin t.degree)
    (fun t i => D.num (t.table.f i).val) degree_time.range
    (fun _ _ i h hi => lookup_time (i := i) h hi)

private theorem cube_time :
    P Code.table.src (fun t => D.num (Completion.cycles (cube t.table.f) (Cover.fin t.degree).xs)) := by
  refine P.cycles items (fun t => cube t.table.f)
    (fun t => t.table.inj.comp (t.table.inj.comp t.table.inj)) degree_time.range ?_
  exact P.tab (fun t : Target => Key.fin t.degree) (fun t => Cover.fin t.degree)
    (fun t i => D.num (cube t.table.f i).val) degree_time.range
    (fun _ _ i h hi => lookup_time h (lookup_time h (lookup_time (i := i) h hi)))

theorem score_time : P Code.table.src (fun r => D.num (score r)) :=
  half (minus (minus (plus degree_time (P.const _ (D.num 1)))
    (count_time.pull forward forward_time)) cube_time)

#print axioms forward_time
#print axioms score_time
end Count.Profile.Member
