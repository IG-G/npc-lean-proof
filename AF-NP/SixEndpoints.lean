import SixGaps
import LinearityIntervals

/-! Derivation of the six interval lengths from the endpoint
criterion. The signed lifts are multiplied by six to clear all denominators.
The kernel checks the lifts, slopes and residue classes against the actual
words. SixIntervalBridge proves completeness of the parametrization. -/
namespace Six.Endpoints
open GapLinearity

abbrev Score := Fin 6
abbrev Dir := Fin 11

def pattern (h : Score) := table[h.val]?.getD patA

def direction (d : Dir) : Vec :=
  [va,vb,vc,vd,ve,vf,vk,vl,vm,vn,vo][d.val]?.getD va

private def vector (xs : List Int) : I → Int := fun i => xs[i.val]?.getD 0

def line : Score → Line I
  | 0 => ⟨vector [2, 1, -1, -1, -1, -2, 2, -1, -1, 1, -1, 2], 11, 7,
          by decide, by decide, 6, 4, by decide, rfl, by decide⟩
  | 1 => ⟨vector [1, 1, -1, -2, 1, -1, 0, 1, -1, 1, -2, 2], 1, 10,
          by decide, by decide, 6, 4, by decide, rfl, by decide⟩
  | 2 => ⟨vector [2, 1, -1, -1, 1, -2, 0, 1, -1, 1, -2, 1], 4, 10,
          by decide, by decide, 6, 4, by decide, rfl, by decide⟩
  | 3 => ⟨vector [1, 1, 0, -2, -1, -2, 2, -1, -1, 1, 0, 2], 6, 3,
          by decide, by decide, 6, 4, by decide, rfl, by decide⟩
  | 4 => ⟨vector [1, 1, 0, -2, 1, -2, 0, 1, -2, 1, 0, 1], 9, 8,
          by decide, by decide, 6, 4, by decide, rfl, by decide⟩
  | _ => ⟨vector [2, 2, 0, -1, -1, -1, 0, -1, -1, -1, 0, 2], 1, 8,
          by decide, by decide, 6, 4, by decide, rfl, by decide⟩

private def lifts : Score → List (Int × List Int)
  | 0 => [
      (36,[0, 0, 54, 42, 120, 96, -66, 42, 162, -18, 54, -72]),
      (42,[0, 0, 66, 48, 138, 84, -72, 42, 186, -18, 42, -84]),
      (30,[18, 0, 54, 30, 114, 60, -48, 30, 150, -6, 30, -60]),
      (24,[0, 0, 48, 36, 96, 72, -48, 24, 132, -12, 36, -48]),
      (30,[0, 0, 42, 36, 102, 60, -48, 30, 138, -18, 30, -60]),
      (24,[6, 0, 36, 30, 84, 48, -36, 24, 120, -12, 24, -48]),
      (30,[12, 0, 54, 36, 120, 78, -54, 30, 168, -12, 36, -60]),
      (42,[6, 0, 66, 48, 144, 84, -66, 42, 198, -18, 42, -84]),
      (84,[6, 0, 120, 96, 276, 174, -132, 84, 384, -48, 96, -168]),
      (60,[6, 0, 96, 78, 222, 138, -102, 60, 306, -30, 66, -120]),
      (84,[12, 0, 132, 102, 300, 198, -144, 84, 414, -42, 102, -168])]
  | 1 => [
      (12,[0, -12, 24, 30, 66, 84, 30, -6, 54, 78, 24, 42]),
      (24,[0, -24, 54, 72, 42, 96, 12, -24, 72, 72, 60, 0]),
      (24,[0, -24, 42, 60, 42, 78, 12, -12, 60, 60, 48, 6]),
      (12,[0, -12, 24, 36, 48, 72, 24, -12, 48, 60, 24, 24]),
      (12,[0, -12, 30, 36, 42, 72, 12, -12, 36, 72, 24, 12]),
      (12,[0, -12, 24, 36, 36, 66, 12, -12, 36, 60, 24, 6]),
      (12,[0, -12, 30, 42, 60, 84, 24, -12, 54, 84, 24, 30]),
      (24,[0, -24, 48, 66, 54, 102, 18, -18, 66, 90, 48, 12]),
      (36,[0, -36, 78, 108, 114, 198, 42, -30, 114, 186, 72, 42]),
      (24,[0, -24, 60, 78, 102, 162, 36, -24, 90, 156, 48, 36]),
      (36,[0, -36, 78, 108, 138, 216, 54, -30, 132, 198, 72, 60])]
  | 2 => [
      (6,[0, 0, 54, 42, -6, 66, 30, 42, 90, 30, 12, 54]),
      (12,[0, 0, 66, 48, -12, 72, 12, 42, 102, 36, 24, 42]),
      (0,[18, 0, 54, 30, 0, 48, 12, 42, 78, 36, 12, 42]),
      (0,[0, 0, 48, 36, 0, 48, 24, 36, 72, 24, 0, 48]),
      (0,[0, 0, 42, 36, 0, 48, 12, 42, 66, 24, 0, 42]),
      (0,[6, 0, 36, 30, 0, 36, 12, 36, 60, 24, 0, 36]),
      (0,[12, 0, 54, 36, 0, 54, 24, 48, 90, 36, 0, 54]),
      (6,[6, 0, 66, 48, -6, 66, 18, 54, 102, 42, 12, 54]),
      (6,[6, 0, 120, 96, -6, 132, 42, 108, 192, 66, 12, 120]),
      (0,[6, 0, 96, 78, 0, 102, 36, 90, 156, 60, 0, 96]),
      (6,[12, 0, 132, 102, -6, 144, 54, 114, 216, 78, 12, 132])]
  | 3 => [
      (57,[0, 18, 54, 114, 102, 144, -114, 102, 84, -18, 36, -108]),
      (78,[0, 12, 66, 156, 126, 168, -156, 126, 96, -42, 24, -144]),
      (66,[0, 6, 54, 132, 108, 144, -132, 108, 78, -30, 24, -120]),
      (48,[0, 12, 48, 108, 84, 120, -96, 84, 72, -24, 24, -96]),
      (54,[0, 12, 42, 108, 90, 120, -108, 90, 72, -30, 12, -96]),
      (48,[0, 6, 36, 96, 78, 108, -96, 78, 66, -24, 12, -84]),
      (63,[0, 18, 54, 126, 108, 150, -126, 102, 84, -24, 24, -108]),
      (81,[0, 12, 66, 162, 132, 180, -162, 132, 102, -42, 24, -144]),
      (150,[0, 30, 120, 300, 246, 342, -300, 246, 198, -78, 48, -264]),
      (123,[0, 24, 96, 246, 204, 282, -246, 198, 162, -66, 36, -216]),
      (162,[0, 36, 132, 324, 270, 378, -324, 264, 216, -78, 60, -288])]
  | 4 => [
      (54,[0, 18, 54, 150, -30, 150, 30, -24, 108, -54, 36, -24]),
      (78,[0, 12, 66, 192, -48, 192, 12, -36, 156, -78, 24, -60]),
      (66,[0, 6, 54, 168, -42, 168, 12, -30, 132, -66, 24, -54]),
      (48,[0, 12, 48, 132, -24, 120, 24, -24, 96, -48, 24, -24]),
      (42,[0, 12, 42, 120, -24, 120, 12, -12, 96, -42, 12, -24]),
      (48,[0, 6, 36, 120, -30, 120, 12, -18, 96, -48, 12, -30]),
      (60,[0, 18, 54, 162, -36, 162, 24, -24, 120, -60, 24, -36]),
      (78,[0, 12, 66, 198, -48, 198, 18, -30, 156, -78, 24, -54]),
      (138,[0, 30, 120, 360, -84, 360, 42, -48, 276, -138, 48, -78]),
      (114,[0, 24, 96, 294, -66, 294, 36, -42, 228, -114, 36, -66]),
      (150,[0, 36, 132, 396, -90, 396, 54, -60, 300, -150, 60, -84])]
  | _ => [
      (-48,[120, 96, 54, 0, -30, 12, 30, -30, -48, 18, 36, 156]),
      (-72,[168, 144, 66, 0, -42, 0, 12, -42, -72, -18, 24, 192]),
      (-60,[132, 120, 54, 0, -30, 6, 12, -30, -60, -12, 24, 156]),
      (-48,[120, 96, 48, 0, -36, 0, 24, -36, -48, 0, 24, 144]),
      (-48,[120, 96, 42, 0, -30, 0, 12, -30, -48, -6, 12, 144]),
      (-42,[96, 84, 36, 0, -24, 6, 12, -24, -36, -6, 12, 120]),
      (-60,[138, 120, 54, 0, -36, 6, 24, -42, -60, 0, 24, 180]),
      (-72,[168, 144, 66, 0, -42, 6, 18, -42, -72, -12, 24, 204]),
      (-132,[318, 264, 120, 0, -84, 12, 42, -84, -132, -12, 48, 396]),
      (-108,[258, 216, 96, 0, -66, 12, 36, -72, -108, -12, 36, 324]),
      (-144,[342, 288, 132, 0, -90, 18, 54, -96, -144, -6, 60, 432])]

def generator (h : Score) (d : Dir) : Piece I :=
  let v := (lifts h)[d.val]?.getD (0, [])
  ⟨vector v.2, v.1, if d.val = h.val then 1 else 0⟩

def row (p : Pat) (v : I → Int) (i : I) :=
  ((p.rows[i.val]?.getD []).map (fun j => v (Fin.ofNat 12 j))).sum

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem signed_data : ∀ h : Score, ∀ i : I,
    row (pattern h) (line h).slope i = 0 ∧
    ((pattern h).r[i.val]?.getD 0 : Int) % 3 = (2 * (line h).slope i) % 3 ∧
    ∀ d : Dir, row (pattern h) (generator h d).lift i = 6 * (direction d i : Int) := by
  decide +kernel

theorem valid (h : Score) (d : Dir) : (line h).Valid (generator h d) := by
  have good : ∀ s : Score, ∀ j : Dir,
      let l := line s
      let p := generator s j
      p.lower % 3 = 0 ∧ l.atPoint p p.lower l.lo = 0 ∧
      l.atPoint p (l.upper p) l.hi = 0 ∧
      (∀ i, 0 ≤ l.atPoint p p.lower i) ∧
      (∀ i, 0 ≤ l.atPoint p (l.upper p) i) ∧
      (∀ i, l.slope i = 0 → 0 < p.lift i) := by decide +kernel
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := good h d
  exact ⟨ha,hb,hc,hd,he,hf⟩

private theorem width (h : Score) (xs : List Dir) (p : Piece I) :
    ((xs.map (generator h)).foldl Piece.add p).width =
      p.width + xs.countP (fun d => d.val == h.val) := by
  induction xs generalizing p with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.foldl_cons,ih,List.countP_cons]
    simp only [Piece.add,generator,beq_iff_eq]
    split <;> omega

/-- A list records a nonzero combination with repetitions. Each score
gets exactly one allowed parameter per occurrence of its own direction. -/
def indices (h : Score) (d : Dir) (xs : List Dir) :
    Count.Iso (Fin ((d::xs).countP (fun j => j.val == h.val)))
      {t // (line h).Allowed ((xs.map (generator h)).foldl Piece.add (generator h d)) t} := by
  have good := (valid h d).combine (xs.map (generator h)) (by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact valid h j)
  have size := width h xs (generator h d)
  have eq : (d::xs).countP (fun j => j.val == h.val) =
      ((xs.map (generator h)).foldl Piece.add (generator h d)).width := by
    rw [size,List.countP_cons]
    simp only [generator,beq_iff_eq]
    split <;> omega
  rw [eq]
  exact good.indices

#print axioms signed_data
#print axioms valid
#print axioms indices
end Six.Endpoints
