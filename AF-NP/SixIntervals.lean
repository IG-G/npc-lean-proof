import SixIntervalBridge

/-! Translate the six exact intervals into disjoint tickets. The same
request is used on every summand, including all five padding coordinates. -/
namespace Six
open Endpoints

abbrev Ticket (a b c d e f : Nat) := Fin a ⊕ Fin b ⊕ Fin c ⊕ Fin d ⊕ Fin e ⊕ Fin f

variable {a b c d e f k l m n o : Nat}

private def score : Ticket a b c d e f → Score
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr (.inl _)))) => 4
  | .inr (.inr (.inr (.inr (.inr _)))) => 5

private def position : Ticket a b c d e f → Nat
  | .inl i => i.val
  | .inr (.inl i) => i.val
  | .inr (.inr (.inl i)) => i.val
  | .inr (.inr (.inr (.inl i))) => i.val
  | .inr (.inr (.inr (.inr (.inl i)))) => i.val
  | .inr (.inr (.inr (.inr (.inr i)))) => i.val

def pat (x : Ticket a b c d e f) := pattern (score x)

def coord (k l m n o : Nat) (x : Ticket a b c d e f) : Vec :=
  extension (score x) (request a b c d e f k l m n o) (position x)

private theorem small (k l m n o : Nat) (x : Ticket a b c d e f) :
    position x < (request a b c d e f k l m n o).countP (fun d => d.val == (score x).val) := by
  rw [request_count]
  rcases x with i | i | i | i | i | i
  all_goals exact i.isLt

theorem pat_mem (x : Ticket a b c d e f) : pat x ∈ table := by
  have yes : ∀ h : Score, pattern h ∈ table := by decide +kernel
  exact yes (score x)

theorem fits_coord (k l m n o : Nat) (x : Ticket a b c d e f) :
    Fits (pat x) (coord k l m n o x) (gaps a b c d e f k l m n o) := by
  rw [← request_gaps]
  exact extension_fits _ _ _ (small k l m n o x)

theorem all_coords {p : Pat} {q : Vec} (hp : p ∈ table)
    (hq : Fits p q (gaps a b c d e f k l m n o)) :
    ∃ x : Ticket a b c d e f, pat x = p ∧ coord k l m n o x = q := by
  have member : ∃ h : Score, pattern h = p := by
    simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
  obtain ⟨h,rfl⟩ := member
  rw [←request_gaps] at hq
  obtain ⟨i,hi,eq⟩ := extension_surjective h _ hq
  rw [request_count] at hi
  match h with
  | 0 => exact ⟨.inl ⟨i,hi⟩,rfl,eq⟩
  | 1 => exact ⟨.inr (.inl ⟨i,hi⟩),rfl,eq⟩
  | 2 => exact ⟨.inr (.inr (.inl ⟨i,hi⟩)),rfl,eq⟩
  | 3 => exact ⟨.inr (.inr (.inr (.inl ⟨i,hi⟩))),rfl,eq⟩
  | 4 => exact ⟨.inr (.inr (.inr (.inr (.inl ⟨i,hi⟩)))),rfl,eq⟩
  | 5 => exact ⟨.inr (.inr (.inr (.inr (.inr ⟨i,hi⟩)))),rfl,eq⟩

private theorem score_inj (u v : Score) (eq : (pattern u).ret = (pattern v).ret) :
    u = v := by
  have inj : ∀ i j : Score, (pattern i).ret 0 = (pattern j).ret 0 →
      (pattern i).ret 4 = (pattern j).ret 4 → i = j := by decide +kernel
  exact inj u v (congrFun eq 0) (congrFun eq 4)

private theorem ticket_inj {x y : Ticket a b c d e f}
    (hs : score x = score y) (hi : position x = position y) : x = y := by
  rcases x with i | i | i | i | i | i <;> rcases y with j | j | j | j | j | j
  all_goals simp only [score,position] at hs hi
  all_goals first
    | exact absurd hs (by decide)
    | rw [show i = j from Fin.ext hi]

theorem coord_inj {x y : Ticket a b c d e f}
    (hs : (pat x).ret = (pat y).ret)
    (hd : (pat x).seg (coord k l m n o x) = (pat y).seg (coord k l m n o y)) : x = y := by
  have eq := score_inj (score x) (score y) hs
  have hi := small k l m n o x
  unfold pat coord at hd
  rw [eq] at hd hi
  exact ticket_inj eq (extension_inj _ _ _ _ hi (small k l m n o y) hd)

#print axioms fits_coord
#print axioms all_coords
#print axioms coord_inj
end Six
