import CountComplete

/-!
Recognize exactly the canonical words for nonempty permutation tables.
Compare the input with its re-encoding and check that every index occurs
among the decoded entries. Equal length then excludes duplicate entries.
-/
namespace Count.Compare
open TreeTime TapeBridge Reduction

private def covered (c : List Nat) : Bool :=
  let l := (Lift.Cover.fin c.length).xs
  decide (D.list (l.map (fun i => D.bit (decide (D.num i.val ∈ c.map D.num)))) =
    D.list (l.map (fun _ => D.bit true)))

private theorem covered_iff (c : List Nat) :
    covered c = true ↔ ∀ i : Fin c.length, i.val ∈ c := by
  unfold covered
  rw [decide_eq_true_eq]
  constructor
  · intro h i
    have same := congrArg D.items h
    rw [D.items_list,D.items_list,List.map_inj_left] at same
    have yes : decide (D.num i.val ∈ c.map D.num) = true :=
      Key.bits.inj (same i ((Lift.Cover.fin _).all i))
    obtain ⟨j,hj,e⟩ := List.mem_map.mp (of_decide_eq_true yes)
    exact D.num_inj e ▸ hj
  · intro h
    exact congrArg D.list (List.map_congr_left (fun i _ =>
      congrArg D.bit (decide_eq_true (List.mem_map_of_mem (f := D.num) (h i)))))

/-- First positions give an injection of the index set into itself.
Its inverse is the forward permutation printed by the table. -/
private theorem as_target (c : List Nat) (pos : 0 < c.length)
    (h : ∀ i : Fin c.length, i.val ∈ c) : ∃ t : Target, tableEntries t = c := by
  let first (i : Fin c.length) : Fin c.length :=
    ⟨c.idxOf i.val,List.idxOf_lt_length_iff.mpr (h i)⟩
  have hit (i : Fin c.length) : c.get (first i) = i.val :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (h i))
  have inj : Function.Injective first := by
    intro i j eq
    exact Fin.ext ((hit i).symm.trans ((congrArg c.get eq).trans (hit j)))
  let l := Lift.Cover.fin c.length
  let p := GraphSlots.asPerm first ⟨inj,Completion.onto l.xs l.all inj⟩
  refine ⟨⟨c.length,pos,p.inv⟩,List.ext_getElem List.length_ofFn ?_⟩
  intro i _ hi
  have row : c.get (p.f (p.g ⟨i,hi⟩)) = (p.g ⟨i,hi⟩).val := hit _
  rw [p.right] at row
  exact (tableEntries_get ⟨c.length,pos,p.inv⟩ ⟨i,hi⟩).trans row.symm

private theorem of_target (t : Target) :
    Binary.decode (printed t) = tableEntries t ∧
      0 < (tableEntries t).length ∧ covered (tableEntries t) = true := by
  refine ⟨Binary.decode_encode _ ?_,by rw [tableEntries_length]; exact t.positive,
    (covered_iff _).mpr ?_⟩
  · intro i hi
    rw [tableEntries_length]
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact (t.table.f j).isLt
  · intro i
    let j : Fin t.degree := ⟨i.val,by rw [← tableEntries_length]; exact i.isLt⟩
    exact List.mem_ofFn.mpr ⟨t.table.g j,congrArg Fin.val (t.table.right j)⟩

theorem decoded_degree (t : Target) : (Binary.decode (printed t)).length = t.degree := by
  rw [(of_target t).1,tableEntries_length]

def canonical (w : Bits) : Bool :=
  let c := Binary.decode w
  if c.length = 0 then false
  else if covered c then decide (word (Binary.encode c) = word w) else false

private theorem word_inj : Function.Injective word := by
  intro u v eq
  have h := congrArg D.items eq
  simp only [word,D.items_list] at h
  exact (List.map_inj_right (fun x y => @Key.inj Bool Key.bits x y)).mp h

theorem canonical_iff (w : Bits) : canonical w = true ↔ ∃ t : Target, printed t = w := by
  constructor
  · intro h
    dsimp only [canonical] at h
    split at h
    · contradiction
    · rename_i pos
      split at h
      · rename_i ok
        obtain ⟨t,eq⟩ := as_target _ (Nat.pos_of_ne_zero pos) ((covered_iff _).mp ok)
        refine ⟨t,?_⟩
        rw [printed,eq]
        exact word_inj (of_decide_eq_true h)
      · contradiction
  · rintro ⟨t,rfl⟩
    obtain ⟨read,pos,ok⟩ := of_target t
    simp only [canonical,read,ite_eq_right (Nat.ne_of_gt pos),ok,↓reduceIte]
    exact decide_eq_true rfl

private theorem mem_time {X : Type} {e i : X → D} {l : X → List D}
    (h : P e (fun x => D.list (l x))) (k : P e i) :
    P e (fun x => D.bit (decide (i x ∈ l x))) := by
  refine (((h.idxOf k).eq h.length).eq (P.const e (.bit false))).cast ?_
  intro x
  by_cases hx : i x ∈ l x
  · have ne : D.num ((l x).idxOf (i x)) ≠ D.num (l x).length :=
      fun eq => Nat.ne_of_lt (List.idxOf_lt_length_iff.mpr hx) (D.num_inj eq)
    simp [hx,ne]
  · simp [hx,List.idxOf_eq_length hx]

theorem length_time : P D.table (fun c => D.num c.length) :=
  (P.length (xs := fun c : List Nat => c.map D.num) (P.arg D.table)).cast
    (fun c => by rw [List.length_map])

private theorem covered_time : P D.table (fun c => D.bit (covered c)) := by
  let l (c : List Nat) := (Lift.Cover.fin c.length).xs
  let k (c : List Nat) := (Key.fin c.length).code
  have indices := length_time.range
  refine P.eq (P.map l k (fun c i => D.bit (decide (D.num i.val ∈ c.map D.num))) indices ?_)
    (P.map l k (fun _ _ => D.bit true) indices (fun _ u _ _ _ => P.const u (.bit true)))
  intro Y r u i hu hi
  exact mem_time hu hi

theorem canonical_time : P word (fun w => D.bit (canonical w)) := by
  have rows := Binary.decode_time
  have empty := (length_time.pull Binary.decode rows).isZero
  have all := covered_time.pull Binary.decode rows
  have same := (Binary.encode_time.pull Binary.decode rows).eq (P.arg word)
  let no := P.const word (.bit false)
  refine (empty.cond no (all.cond same no)).cast ?_
  intro w
  simp only [canonical,decide_eq_true_eq]
  split <;> first | rfl | split <;> rfl

-- A zero row alone is canonical. A leading zero digit spells the same
-- table but fails the round trip, and two zero rows miss index one.
#guard canonical [false]
#guard canonical (Binary.encode [2,0,1])
#guard !canonical [true,false,false]
#guard !canonical [false,false]
#guard !canonical []
#guard !canonical [true]

#print axioms canonical_iff
#print axioms canonical_time
end Count.Compare
