import SixWire
import SixLookup

/-! The two lookup tables store paths before and after each identification.
Slots 36 to 47 represent the prescribed ends of the twelve physical rows.
When an exposed end meets phase zero the other marker is forced. -/
namespace Six.Check

def join (m u v : Nat) (k : Nat → Bool) : Bool :=
  let x := get m u
  let y := get m (Nat.add 48 v)
  if x == v || (36 ≤ x && 36 ≤ y && x != y) then true
  else k (put (put m y x) (Nat.add 48 x) y)

def glue (m i j t : Nat) (k : Nat → Bool) : Bool :=
  join m (3*i) (3*j+t) fun m =>
  join m (3*i+1) (3*j+(t+1)%3) fun m =>
  join m (3*i+2) (3*j+(t+2)%3) k

def priority (m b i : Nat) :=
  Nat.add (Nat.div (get m (Nat.add (Nat.add 1 b) (Nat.mul 3 i))) 36)
      (Nat.div (get m (Nat.add (Nat.add 2 b) (Nat.mul 3 i))) 36)

def pick (m b : Nat) : List Nat → Nat
  | [] => 0
  | [i] => i
  | i::j::l =>
    let a := pick m b (j::l)
    bif Nat.ble (priority m b a) (priority m b i) then i else a

def each (l : List Nat) (a i : Nat) (k : Nat → Bool) : Bool :=
  if 36 ≤ a then !l.contains i || k i else l.all k

def choices (m : Nat) (src dst : List Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  let i := pick m 0 src
  let j := pick m 48 dst
  if priority m 0 i < priority m 48 j then
    [0,1,2].all fun t =>
      let y := get m (48+(3*j+t))
      each src y (get start (48+y) / 3) fun a => k a j t
  else
    [0,1,2].all fun t =>
      let x := get m (3*i+(3-t)%3)
      each dst x (x-36) fun b => k i b t

def ok (w : Nat) : Bool :=
  ((List.range 12).map (fun i => get w i)).sum % 3 != 0 ||
    lookup w

def walk : Nat → List Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, _, w => ok w
  | n+1, src, dst, m, w =>
    choices m src dst fun i j t =>
      glue m i j t fun m =>
        walk n (src.erase i) (dst.erase j) m (put w i (3*j+t))

def verified := walk 12 (List.range 12) (List.range 12) start 0

end Six.Check
