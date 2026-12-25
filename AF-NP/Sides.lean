import Lift
import Tracks

/-!
Turning an arbitrary solution on the chart of Section 178 into the two
oriented inputs of Section 182. The saturation argument is applied to an
enumeration built from an enumeration of the original labels.
-/
namespace Lift

open Boundary Boundary.Colour Point

variable {I : Type}

structure Cover (I : Type) where
  xs : List I
  nodup : xs.Nodup
  all : ∀ i, i ∈ xs

structure Bounds (s : Chart I) where
  M : Nat
  large : 2 ≤ s.L
  margin : M + 1 < 2 * s.L
  low : ∀ i, s.L ≤ s.h i
  high : ∀ i, s.h i + 1 ≤ M

def encodeBounds (H J : Perm I) (part : I → Nat) (m : Nat) (hm : 0 < m)
    (bound : ∀ i, part i < m) : Bounds (encode H J part m hm) where
  M := 100 * m + 4 * m + 1
  large := by simp [encode]; omega
  margin := by simp [encode]; omega
  low i := by simp [encode]
  high i := by have := bound i; simp [encode]; omega

def flipColour : Colour → Colour
  | B => B
  | G => F
  | F => G

namespace Chart

variable (s : Chart I)

def colour : Point s → Colour
  | A _ | D _ | Z _ => B
  | GA .. | GD .. | GZ .. => G
  | FA .. | FD .. | FZ .. => F

def greenLen : Point s → Nat
  | GA i k _ | GD i k _ => s.h i - k
  | GZ i k _ => s.h i + 1 - k
  | _ => 0

def greenDest : Point s → Point s
  | GA i .. => D i
  | GD i .. => Z i
  | GZ i .. => A (s.J.f i)
  | a => a

def whiteLen : Point s → Nat
  | FA _ k _ | FD _ k _ | FZ _ k _ => k + 1
  | _ => 0

def whiteDest : Point s → Point s
  | FA i .. => A i
  | FD i .. => D i
  | FZ i .. => Z i
  | a => a

def T (R : Perm (Point s)) : Perm (Point s) := R.inv.comp s.target


end Chart

theorem Cover.ofFn {n : Nat} {f : Fin n → I} (inj : Function.Injective f) :
    (List.ofFn f).Nodup := by
  refine List.pairwise_iff_getElem.mpr ?_
  intro i j hi hj lt e
  rw [List.getElem_ofFn, List.getElem_ofFn] at e
  exact Nat.ne_of_lt lt (congrArg Fin.val (inj e))

def Cover.fin (m : Nat) : Cover (Fin m) where
  xs := List.ofFn id
  nodup := Cover.ofFn (fun _ _ h => h)
  all i := List.mem_ofFn.mpr ⟨i, rfl⟩

theorem Cover.perm (l : Cover I) (p : Perm I) : (l.xs.map p.f).Perm l.xs := by
  have nd : (l.xs.map p.f).Nodup := by
    refine List.pairwise_map.mpr ?_
    exact List.Pairwise.imp (fun ne eq => ne (p.inj eq)) l.nodup
  exact (List.perm_ext_iff_of_nodup nd l.nodup).mpr (fun i =>
    ⟨fun _ => l.all i, fun _ => List.mem_map.mpr ⟨p.g i, l.all _, p.right _⟩⟩)

namespace Chart
variable (s : Chart I)

def block (i : I) : List (Point s) :=
  A i :: D i :: Z i ::
   (List.ofFn (fun k : Fin (s.h i) => GA i k.val k.isLt) ++
   (List.ofFn (fun k : Fin (s.h i) => GD i k.val k.isLt) ++
   (List.ofFn (fun k : Fin (s.h i + 1) => GZ i k.val (by omega)) ++
   (List.ofFn (fun k : Fin s.L => FA i k.val k.isLt) ++
   (List.ofFn (fun k : Fin s.L => FD i k.val k.isLt) ++
    List.ofFn (fun k : Fin s.L => FZ i k.val k.isLt))))))

def label : Point s → I
  | A i | D i | Z i => i
  | GA i .. | GD i .. | GZ i .. | FA i .. | FD i .. | FZ i .. => i

private theorem appendTrack {n : Nat} {f : Fin n → I} {xs : List I}
    (inj : Function.Injective f) (disj : ∀ i, f i ∉ xs) (nd : xs.Nodup) :
    (List.ofFn f ++ xs).Nodup := by
  refine List.pairwise_append.mpr ⟨Cover.ofFn inj, nd, ?_⟩
  intro a ha b hb eq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact disj i (eq.symm ▸ hb)

theorem block_nodup (i : I) : (s.block i).Nodup := by
  unfold block
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩⟩
  · simp [List.mem_ofFn]
  · simp [List.mem_ofFn]
  · simp [List.mem_ofFn]
  repeat
    refine appendTrack (by intro a b e; apply Fin.ext; simpa using e)
      (by intro a; simp [List.mem_ofFn]) ?_
  exact Cover.ofFn (by intro a b e; apply Fin.ext; simpa using e)

theorem block_label {i : I} {a : Point s} (h : a ∈ s.block i) : s.label a = i := by
  simp only [block, List.mem_cons, List.mem_append, List.mem_ofFn] at h
  rcases h with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem in_block (a : Point s) : a ∈ s.block (s.label a) := by
  cases a <;> simp [block, label, List.mem_ofFn, -List.ofFn_succ]
  all_goals exact ⟨⟨_, by omega⟩, rfl⟩

def cover (l : Cover I) : Cover (Point s) where
  xs := l.xs.flatMap s.block
  nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun i _ => s.block_nodup i, ?_⟩
    refine List.Pairwise.imp ?_ l.nodup
    intro i j ne a ha b hb e
    subst b
    exact ne ((s.block_label ha).symm.trans (s.block_label hb))
  all a := List.mem_flatMap.mpr ⟨_, l.all _, s.in_block a⟩

theorem degree (l : Cover I) :
    (s.cover l).xs.length = (l.xs.map (fun i => 4 + 3 * s.h i + 3 * s.L)).sum := by
  change (l.xs.flatMap s.block).length = _
  rw [List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp [block]
  omega


theorem fixC (a : Point s) : s.colour a = F ↔ s.C a = a := by
  cases a <;> simp [colour, C] <;> split <;> simp

theorem fixD (a : Point s) : s.colour a = G ↔ s.backE a = a := by
  cases a with
  | FA i k t | FD i k t | FZ i k t => cases k <;> simp [colour, backE]
  | _ => simp [colour, backE]

theorem fromC (a : Point s) : s.colour a = B → s.colour (s.C a) = G := by
  cases a <;> simp [colour, C]

theorem fromD (a : Point s) : s.colour a = B → s.colour (s.backE a) = F := by
  cases a <;> simp [colour, backE]

variable (R : Perm (Point s))
    (eq : ∀ a, s.C a = R.f (R.f (s.X.f (R.f a))))

include eq in
theorem pairing (a : Point s) :
    s.C a = (s.T R).f ((s.T R).f (s.backE ((s.T R).f a))) := by
  refine (Boundary.transfer s.C R.f s.X.f (s.T R).f s.backE
    (fun i => ⟨_, (s.T R).right i⟩) ?_ R.inj ?_ ?_).mp eq a
  · intro i
    exact (R.right (s.C i)).symm
  · intro i
    rw [s.XC, s.backE_E]
  · intro i
    rw [s.XC, s.E_backE]

include eq in
theorem reversePairing (a : Point s) :
    s.backE a = (s.T R).g ((s.T R).g (s.C ((s.T R).g a))) := by
  rw [s.pairing R eq, Perm.right, Perm.left, Perm.left]

def greenData : Boundary.Data (Point s) where
  col := s.colour
  t := (s.T R).f
  C := s.C
  D := s.backE
  inj := (s.T R).inj
  injD := s.aux.inv.inj
  equation := s.pairing R eq
  fixC := s.fixC
  fixD := s.fixD
  fromC := s.fromC
  fromD := s.fromD

private theorem flipB (c : Colour) : flipColour c = B ↔ c = B := by cases c <;> decide
private theorem flipG (c : Colour) : flipColour c = G ↔ c = F := by cases c <;> decide
private theorem flipF (c : Colour) : flipColour c = F ↔ c = G := by cases c <;> decide

def whiteData : Boundary.Data (Point s) where
  col i := flipColour (s.colour i)
  t := (s.T R).g
  C := s.backE
  D := s.C
  inj := (s.T R).inv.inj
  injD := s.target.inj
  equation := s.reversePairing R eq
  fixC i := (flipF _).trans (s.fixD i)
  fixD i := (flipG _).trans (s.fixC i)
  fromC i b := (flipG _).mpr (s.fromD i ((flipB _).mp b))
  fromD i b := (flipF _).mpr (s.fromC i ((flipB _).mp b))

variable (finite : Cover I) (bounds : Bounds s)

include finite eq in
theorem greenExact (i : Point s) : (s.greenData R eq).exactAt i := by
  let l := s.cover finite
  exact (s.greenData R eq).saturation l.xs (l.perm (s.T R))
    (l.perm s.target) (l.perm s.aux.inv) i (l.all i)

include finite eq in
theorem whiteExact (i : Point s) : (s.whiteData R eq).exactAt i := by
  let l := s.cover finite
  exact (s.whiteData R eq).saturation l.xs (l.perm (s.T R).inv)
    (l.perm s.aux.inv) (l.perm s.target) i (l.all i)

private theorem lastBlack {α : Type} {d : Boundary.Data α} {i : α}
    (exactAt : d.exactAt i) (g : d.col i = G) (b : d.col (d.t i) = B) :
    d.col (d.C i) = B := by
  have e := exactAt.2.1
  cases h : d.col (d.C i) <;> first | rfl | simp [Boundary.Data.b, black, green, h, g, b] at e


theorem greenStep (i : Point s) (g : s.colour i = G) :
    s.greenLen i = s.greenLen (s.C i) + 1 ∧ s.greenDest i = s.greenDest (s.C i) := by
  cases i with
  | GA i k t | GD i k t =>
    by_cases h : k + 1 < s.h i <;> simp [C, greenLen, greenDest, h] <;> omega
  | GZ i k t =>
    by_cases h : k < s.h i <;> simp [C, greenLen, greenDest, h] <;> omega
  | _ => contradiction

theorem whiteStep (i : Point s) (g : flipColour (s.colour i) = G) :
    s.whiteLen i = s.whiteLen (s.backE i) + 1 ∧
    s.whiteDest i = s.whiteDest (s.backE i) := by
  cases i with
  | FA i k t | FD i k t | FZ i k t => cases k <;> exact ⟨rfl, rfl⟩
  | _ => contradiction

def greenSide : Tracks.Side (Point s) where
  col := s.colour
  t := (s.T R).f
  C := s.C
  len := s.greenLen
  dest := s.greenDest
  L := s.L
  M := bounds.M
  large := bounds.large
  margin := bounds.margin
  onto i := ⟨_, (s.T R).right i⟩
  inj := (s.T R).inj
  pred i := ⟨_, s.C_backC i⟩
  fixed i := (s.fixC i).mp
  high a := by
    cases a with
    | GA i k t | GD i k t | GZ i k t =>
      have := bounds.high i
      simp [greenLen]
      omega
    | _ => exact Nat.zero_le _
  first a b := by
    cases a with
    | A i | D i | Z i =>
      have := bounds.low i
      simp [greenLen, C]
      omega
    | _ => contradiction
  hit i b := by cases i <;> first | exact ⟨rfl, rfl⟩ | contradiction
  step := s.greenStep
  law i := ((s.greenData R eq).cStep i).mpr
  last i := lastBlack (s.greenExact R eq finite i)
  win i := (s.greenExact R eq finite i).1

def whiteSide : Tracks.Side (Point s) where
  col i := flipColour (s.colour i)
  t := (s.T R).g
  C := s.backE
  len := s.whiteLen
  dest := s.whiteDest
  L := s.L
  M := bounds.M
  large := bounds.large
  margin := bounds.margin
  onto i := ⟨_, (s.T R).left i⟩
  inj := (s.T R).inv.inj
  pred i := ⟨_, s.backE_E i⟩
  fixed i := ((s.whiteData R eq).fixC i).mp
  high a := by
    cases a with
    | FA i k t | FD i k t | FZ i k t =>
      have := bounds.low i
      have := bounds.high i
      simp [whiteLen]
      omega
    | _ => exact Nat.zero_le _
  first a b := by
    have := s.whitePos
    cases a with
    | A i | D i | Z i => simp [backE, whiteLen]; omega
    | _ => contradiction
  hit i b := by cases i <;> first | exact ⟨rfl, rfl⟩ | contradiction
  step := s.whiteStep
  law i := ((s.whiteData R eq).cStep i).mpr
  last i := lastBlack (s.whiteExact R eq finite i)
  win i := (s.whiteExact R eq finite i).1

#print axioms degree
#print axioms greenSide
#print axioms whiteSide

end Chart
end Lift
