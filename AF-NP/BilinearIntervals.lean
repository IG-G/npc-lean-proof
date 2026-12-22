import BilinearGaps

/-! Exact interval classification for four adjacent pairs. The four
parameters are actual nonnegative coordinates of the arc extensions.
For any nonnegative padding k, each interval starts at zero and the
isolated fifth pattern fails a strict length constraint. -/
namespace Bilinear

abbrev Ticket (a b c d : Nat) := Fin a ⊕ Fin b ⊕ Fin c ⊕ Fin d

def pat {a b c d : Nat} : Ticket a b c d → Pat
  | .inl _ => patA
  | .inr (.inl _) => patB
  | .inr (.inr (.inl _)) => patU
  | .inr (.inr (.inr _)) => patD

private def lineA (a b c d k i : Nat) : Vec :=
  vec (a-1-i) i (4*a+2*b+4*c+2*d+3*k-1-i) (3*a+b+2*c+d+2*k+i)
      (2*a+3*b+4*c+3*d+2*k-1-i) i (2*a+2*b+4*c+2*d+2*k-1-i) (2*b+2*c+d+k+i)

private def lineB (a b c d k i : Nat) : Vec :=
  vec (a+b+2*c+d+k+i) i (3*a+b+2*c+d+2*k-1-i) (5*a+3*b+6*c+4*d+4*k+i)
      (b-1-i) (a+2*b+k-1-2*i) (2*a+2*b+4*c+2*d+2*k-1) (2*c+d+i)

private def lineU (a b c d k i : Nat) : Vec :=
  vec (a+2*b+2*c+d+k-1) (3*a+2*b+2*c+2*d+2*k+i) (a+b+2*c+d+k-1-i) (2*a+k+i)
      (2*a+2*b+4*c+2*d+2*k-1-i) (2*c-1-2*i) i (3*a+3*b+4*c+3*d+3*k+i)

private def lineD (a b c d k i : Nat) : Vec :=
  vec (a+2*b+2*c+d+k-1) (2*d-2-2*i) (4*a+2*b+4*c+2*d+3*k-1)
      (2*a+b+2*c+4*d+2*k-2-2*i) (a+2*b+2*c+k+i) i (a+b+2*c+k+i) (3*a+2*b+4*c+2*k+i)

def coord {a b c d : Nat} (k : Nat) : Ticket a b c d → Vec
  | .inl i => lineA a b c d k i.val
  | .inr (.inl i) => lineB a b c d k i.val
  | .inr (.inr (.inl i)) => lineU a b c d k i.val
  | .inr (.inr (.inr i)) => lineD a b c d k i.val

variable {a b c d k : Nat} {q : Vec}

theorem pat_mem (x : Ticket a b c d) : pat x ∈ table := by
  rcases x with i|i|i|i
  all_goals simp only [table,List.mem_cons,pat,true_or,or_true]

private theorem systemA :
    Fits patA q (gaps a b c d k) ↔
    (2+3*q 1)+((2+3*q 1)+((1+3*q 0)+((1+3*q 6)+(0)))) = 3 * gaps a b c d k 0 ∧
    (1+3*q 0)+((2+3*q 7)+(0)) = 3 * gaps a b c d k 1 ∧
    (2+3*q 3)+((2+3*q 7)+((1+3*q 2)+((1+3*q 4)+(0)))) = 3 * gaps a b c d k 2 ∧
    (1+3*q 2)+((2+3*q 5)+(0)) = 3 * gaps a b c d k 3 ∧
    (2+3*q 5)+((2+3*q 5)+((1+3*q 4)+((1+3*q 2)+(0)))) = 3 * gaps a b c d k 4 ∧
    (1+3*q 4)+((2+3*q 3)+(0)) = 3 * gaps a b c d k 5 ∧
    (2+3*q 7)+((2+3*q 3)+((1+3*q 6)+((1+3*q 0)+(0)))) = 3 * gaps a b c d k 6 ∧
    (1+3*q 6)+((2+3*q 1)+(0)) = 3 * gaps a b c d k 7 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    exact eight _ h0 h1 h2 h3 h4 h5 h6 h7

private theorem fitA (i : Nat) (hi : i < a) :
    Fits patA (lineA a b c d k i) (gaps a b c d k) := by
  rw [systemA]
  simp only [lineA,gaps,va,vb,vc,vd,vk,vec]
  repeat' apply And.intro
  all_goals omega

private theorem forceA (h : Fits patA q (gaps a b c d k)) :
    q 1 < a ∧ lineA a b c d k (q 1) = q := by
  rw [systemA] at h
  simp only [gaps,va,vb,vc,vd,vk,vec] at h
  constructor
  · omega
  · funext i
    revert i
    apply eight
    all_goals simp only [lineA,vec] <;> first | rfl | omega

private theorem systemB :
    Fits patB q (gaps a b c d k) ↔
    (1+3*q 1)+((1+3*q 7)+((2+3*q 4)+((2+3*q 2)+(0)))) = 3 * gaps a b c d k 0 ∧
    (1+3*q 0)+((2+3*q 4)+(0)) = 3 * gaps a b c d k 1 ∧
    (1+3*q 3)+((3+3*q 6)+((1+3*q 0)+((1+3*q 5)+(0)))) = 3 * gaps a b c d k 2 ∧
    (2+3*q 2)+((1+3*q 0)+(0)) = 3 * gaps a b c d k 3 ∧
    (1+3*q 5)+((1+3*q 3)+((1+3*q 7)+(0))) = 3 * gaps a b c d k 4 ∧
    (2+3*q 4)+((1+3*q 3)+(0)) = 3 * gaps a b c d k 5 ∧
    (1+3*q 7)+((1+3*q 5)+((2+3*q 2)+((1+3*q 1)+((3+3*q 6)+((1+3*q 1)+(0)))))) = 3 * gaps a b c d k 6 ∧
    (3+3*q 6)+(0) = 3 * gaps a b c d k 7 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    exact eight _ h0 h1 h2 h3 h4 h5 h6 h7

private theorem fitB (i : Nat) (hi : i < b) :
    Fits patB (lineB a b c d k i) (gaps a b c d k) := by
  rw [systemB]
  simp only [lineB,gaps,va,vb,vc,vd,vk,vec]
  repeat' apply And.intro
  all_goals omega

private theorem forceB (h : Fits patB q (gaps a b c d k)) :
    q 1 < b ∧ lineB a b c d k (q 1) = q := by
  rw [systemB] at h
  simp only [gaps,va,vb,vc,vd,vk,vec] at h
  constructor
  · omega
  · funext i
    revert i
    apply eight
    all_goals simp only [lineB,vec] <;> first | rfl | omega

private theorem systemU :
    Fits patU q (gaps a b c d k) ↔
    (1+3*q 1)+((1+3*q 6)+((1+3*q 5)+(0))) = 3 * gaps a b c d k 0 ∧
    (3+3*q 0)+(0) = 3 * gaps a b c d k 1 ∧
    (1+3*q 3)+((1+3*q 7)+((2+3*q 4)+((3+3*q 0)+((2+3*q 2)+(0))))) = 3 * gaps a b c d k 2 ∧
    (2+3*q 2)+((2+3*q 2)+((1+3*q 3)+((1+3*q 6)+(0)))) = 3 * gaps a b c d k 3 ∧
    (1+3*q 5)+((1+3*q 1)+((1+3*q 7)+(0))) = 3 * gaps a b c d k 4 ∧
    (2+3*q 4)+((1+3*q 1)+(0)) = 3 * gaps a b c d k 5 ∧
    (1+3*q 7)+((1+3*q 5)+((3+3*q 0)+((1+3*q 3)+(0)))) = 3 * gaps a b c d k 6 ∧
    (1+3*q 6)+((2+3*q 4)+(0)) = 3 * gaps a b c d k 7 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    exact eight _ h0 h1 h2 h3 h4 h5 h6 h7

private theorem fitU (i : Nat) (hi : i < c) :
    Fits patU (lineU a b c d k i) (gaps a b c d k) := by
  rw [systemU]
  simp only [lineU,gaps,va,vb,vc,vd,vk,vec]
  repeat' apply And.intro
  all_goals omega

private theorem forceU (h : Fits patU q (gaps a b c d k)) :
    q 6 < c ∧ lineU a b c d k (q 6) = q := by
  rw [systemU] at h
  simp only [gaps,va,vb,vc,vd,vk,vec] at h
  constructor
  · omega
  · funext i
    revert i
    apply eight
    all_goals simp only [lineU,vec] <;> first | rfl | omega

private theorem systemD :
    Fits patD q (gaps a b c d k) ↔
    (2+3*q 1)+((2+3*q 7)+((2+3*q 5)+(0))) = 3 * gaps a b c d k 0 ∧
    (3+3*q 0)+(0) = 3 * gaps a b c d k 1 ∧
    (2+3*q 3)+((2+3*q 6)+((3+3*q 0)+((3+3*q 2)+((2+3*q 4)+(0))))) = 3 * gaps a b c d k 2 ∧
    (3+3*q 2)+(0) = 3 * gaps a b c d k 3 ∧
    (2+3*q 5)+((3+3*q 0)+((2+3*q 3)+((2+3*q 7)+(0)))) = 3 * gaps a b c d k 4 ∧
    (2+3*q 4)+((3+3*q 2)+((2+3*q 5)+((2+3*q 1)+(0)))) = 3 * gaps a b c d k 5 ∧
    (2+3*q 7)+((2+3*q 4)+((2+3*q 3)+(0))) = 3 * gaps a b c d k 6 ∧
    (2+3*q 6)+((2+3*q 1)+((2+3*q 6)+(0))) = 3 * gaps a b c d k 7 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    exact eight _ h0 h1 h2 h3 h4 h5 h6 h7

private theorem fitD (i : Nat) (hi : i < d) :
    Fits patD (lineD a b c d k i) (gaps a b c d k) := by
  rw [systemD]
  simp only [lineD,gaps,va,vb,vc,vd,vk,vec]
  repeat' apply And.intro
  all_goals omega

private theorem forceD (h : Fits patD q (gaps a b c d k)) :
    q 5 < d ∧ lineD a b c d k (q 5) = q := by
  rw [systemD] at h
  simp only [gaps,va,vb,vc,vd,vk,vec] at h
  constructor
  · omega
  · funext i
    revert i
    apply eight
    all_goals simp only [lineD,vec] <;> first | rfl | omega

private theorem systemF :
    Fits patF q (gaps a b c d k) ↔
    (1+3*q 1)+((2+3*q 2)+(0)) = 3 * gaps a b c d k 0 ∧
    (1+3*q 0)+((1+3*q 4)+((1+3*q 1)+(0))) = 3 * gaps a b c d k 1 ∧
    (2+3*q 3)+((2+3*q 2)+((1+3*q 1)+((2+3*q 3)+((2+3*q 3)+(0))))) = 3 * gaps a b c d k 2 ∧
    (2+3*q 2)+((1+3*q 0)+(0)) = 3 * gaps a b c d k 3 ∧
    (1+3*q 5)+((2+3*q 6)+(0)) = 3 * gaps a b c d k 4 ∧
    (1+3*q 4)+((1+3*q 0)+((1+3*q 5)+(0))) = 3 * gaps a b c d k 5 ∧
    (2+3*q 7)+((2+3*q 6)+((1+3*q 5)+((2+3*q 7)+((2+3*q 7)+(0))))) = 3 * gaps a b c d k 6 ∧
    (2+3*q 6)+((1+3*q 4)+(0)) = 3 * gaps a b c d k 7 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    exact eight _ h0 h1 h2 h3 h4 h5 h6 h7

private theorem forceF (h : Fits patF q (gaps a b c d k)) : False := by
  rw [systemF] at h
  simp only [gaps,va,vb,vc,vd,vk,vec] at h
  omega

/-- Every ticket determines a point of the prescribed interval. -/
theorem fits_coord (k : Nat) (x : Ticket a b c d) :
    Fits (pat x) (coord k x) (gaps a b c d k) := by
  rcases x with i | i | i | i
  · exact fitA _ i.isLt
  · exact fitB _ i.isLt
  · exact fitU _ i.isLt
  · exact fitD _ i.isLt

/-- All other rows of the finite table are impossible. -/
theorem all_coords {p : Pat} (hp : p ∈ table)
    (hq : Fits p q (gaps a b c d k)) :
    ∃ x : Ticket a b c d, pat x = p ∧ coord k x = q := by
  simp only [table,List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | h
  · obtain ⟨le,eq⟩ := forceA hq
    exact ⟨.inl ⟨q 1,le⟩,rfl,eq⟩
  · obtain ⟨le,eq⟩ := forceB hq
    exact ⟨.inr (.inl ⟨q 1,le⟩),rfl,eq⟩
  · obtain ⟨le,eq⟩ := forceU hq
    exact ⟨.inr (.inr (.inl ⟨q 6,le⟩)),rfl,eq⟩
  · obtain ⟨le,eq⟩ := forceD hq
    exact ⟨.inr (.inr (.inr ⟨q 5,le⟩)),rfl,eq⟩
  · exact False.elim (forceF hq)
  · exact False.elim (Separation.excluded h hq)

/-- The return permutation identifies the interval, and one length
coordinate then identifies the index. -/
theorem coord_inj {x y : Ticket a b c d}
    (hs : (pat x).ret = (pat y).ret)
    (hd : (pat x).seg (coord k x) = (pat y).seg (coord k y)) : x = y := by
  rcases x with i | i | i | i <;> rcases y with j | j | j | j
  all_goals first
    | have h := congrFun hs 0; simp only [pat] at h; exact absurd h (by decide)
    | have h := congrFun hs 2; simp only [pat] at h; exact absurd h (by decide)
    | skip
  · have eq := congrFun hd 1
    change 2 + 3*i.val = 2 + 3*j.val at eq
    rw [show i = j from Fin.ext (by omega)]
  · have eq := congrFun hd 1
    change 1 + 3*i.val = 1 + 3*j.val at eq
    rw [show i = j from Fin.ext (by omega)]
  · have eq := congrFun hd 6
    change 1 + 3*i.val = 1 + 3*j.val at eq
    rw [show i = j from Fin.ext (by omega)]
  · have eq := congrFun hd 5
    change 2 + 3*i.val = 2 + 3*j.val at eq
    rw [show i = j from Fin.ext (by omega)]

#print axioms fits_coord
#print axioms all_coords
#print axioms coord_inj
end Bilinear
