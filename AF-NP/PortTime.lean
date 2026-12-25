import GraphTime

/-! Generating the free ends and dispatching by their three tags.
A product end and a copy end keep their entire payload, including
the point and the side. -/
namespace TreeTime
open GraphSlots FourPositions
variable {X : Type} {e : X → D}

namespace P

theorem label {a : X → D} (h : P e a) (n : Nat) :
    P e (fun x => D.pair (.num n) (a x)) := (P.const e (.num n)).pair h

theorem pointCases {p : X → Point} (v : X → Point → D)
    (h : P e (fun x => Key.point (p x))) (s : ∀ i, P e (fun x => v x i)) :
    P e (fun x => v x (p x)) := by
  refine ((h.eq (P.const _ (Key.point .A))).cond (s .A)
    ((h.eq (P.const _ (Key.point .B))).cond (s .B)
    ((h.eq (P.const _ (Key.point .C))).cond (s .C) (s .D)))).cast ?_
  intro x
  cases p x <;> simp [Key.point]

theorem backPoint {p : X → Point} (h : P e (fun x => Key.point (p x))) :
    P e (fun x => Key.point (back (p x))) :=
  pointCases (fun _ i => Key.point (back i)) h (fun _ => P.const e _)

theorem slotCases {p : X → Slot} (v : X → Slot → D)
    (h : P e (fun x => Key.slot (p x))) (s : ∀ i, P e (fun x => v x i)) :
    P e (fun x => v x (p x)) := by
  refine ((h.eq (P.const _ (Key.slot .a))).cond (s .a)
    ((h.eq (P.const _ (Key.slot .b))).cond (s .b) (s .c))).cast ?_
  intro x
  cases p x <;> simp [Key.slot]

theorem listTag {A : X → Type} {k : ∀ x, Key (A x)} {l : ∀ x, Lift.Cover (A x)}
    (h : P e (fun x => (k x).pack (l x).xs)) (n : Nat) :
    P e (fun x => D.list ((l x).xs.map (fun i => .pair (.num n) (k x i)))) :=
  P.map (fun x => (l x).xs) (fun x => (k x).code) _ h
    (fun _ _ _ _ hi => hi.label n)

theorem Each.port (a : X → Graph) {f : ∀ x, Port (a x).E → D}
    (prod : Each e (fun x => (a x).occ.prod Key.point)
      (fun x z => f x (.prod z.1.1 z.1.2 z.2)))
    (dup : Each e (fun x => ((a x).copy.prod Key.bits).prod Key.point)
      (fun x z => f x (.dup z.1.1 z.1.2 z.2)))
    (spare : Each e (fun _ => Key.bits) (fun x b => f x (.spare b))) :
    Each e (fun x => (a x).port) f := by
  obtain ⟨p,hp⟩ := prod
  obtain ⟨q,hq⟩ := dup
  obtain ⟨t,ht⟩ := spare
  let raw := Prog.pair (.fst .arg) (.snd (.snd .arg))
  let tag := Prog.fst (.snd .arg)
  refine ⟨.branch (.eq tag .nil) (.comp p raw)
    (.branch (.eq tag (.pair .nil .nil)) (.comp q raw) (.comp t raw)),?_⟩
  rintro ⟨x,i⟩
  cases i with
  | prod d j i => exact hp ⟨x,((d,j),i)⟩
  | dup k j i => exact hq ⟨x,((k,j),i)⟩
  | spare b => exact ht ⟨x,b⟩

end P

variable (a : X → Graph)

theorem occ_time (h : P e (fun x => (a x).code)) :
    P e (fun x => (a x).occ.pack (a x).os.xs) :=
  P.cross _ _ _ _ (P.cross _ _ _ _ h.fst (P.const _ _)) (P.const _ _)

theorem copy_time (h : P e (fun x => (a x).code)) :
    P e (fun x => (a x).copy.pack (copies (a x).l).xs) :=
  P.cross _ _ _ _ (occ_time a h) (P.const _ _)

theorem port_time (h : P e (fun x => (a x).code)) :
    P e (fun x => (a x).port.pack (a x).ps.xs) := by
  have point := P.const e (Key.point.pack points.xs)
  have both := P.const e (Key.bits.pack bits.xs)
  have prod := P.cross _ (fun _ => Key.point) _ (fun _ => points) (occ_time a h) point
  have side := P.cross _ (fun _ => Key.bits) _ (fun _ => bits) (copy_time a h) both
  have dup := P.cross _ (fun _ => Key.point) _ (fun _ => points) side point
  let last := [D.pair (.num 2) (.bit false),D.pair (.num 2) (.bit true)]
  have spare : P e (fun _ => D.list last) := P.const _ _
  refine ((prod.listTag 0).append ((dup.listTag 1).append spare)).cast ?_
  intro x
  simp only [Key.pack,Graph.ps,portCover,List.map_append,List.map_map]
  rfl

#print axioms port_time
end TreeTime
