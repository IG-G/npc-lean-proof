import BilinearTable

/-! A finite check for the three-phase diagrams. The two lookup tables
record paths before and after each local identification. Slots 24 to 31
represent the eight prescribed ends of the physical rows. -/
namespace Bilinear.Check

def get (m i : Nat) := (m >>> (5*i)) &&& 31

def put (m i x : Nat) := m ^^^ ((get m i ^^^ x) <<< (5*i))

def start : Nat := 1427763163023884351328946541723729925568986286106041524752067687530446761719909162164887355167802

def join (m u v : Nat) (k : Nat → Bool) : Bool :=
  let x := get m u
  let y := get m (32+v)
  if x == v || (24 ≤ x && 24 ≤ y && x != y) then true
  else k (put (put m y x) (32+x) y)

def glue (m i j t : Nat) (k : Nat → Bool) : Bool :=
  join m (3*i) (3*j+t) fun m =>
  join m (3*i+1) (3*j+(t+1)%3) fun m =>
  join m (3*i+2) (3*j+(t+2)%3) k

def priority (m i : Nat) :=
  get m (3*i) / 24 + get m (3*i+1) / 24 + get m (3*i+2) / 24

def pick (m : Nat) : List Nat → Nat
  | [] => 0
  | [i] => i
  | i::j::l =>
    let b := pick m (j::l)
    if priority m i < priority m b then b else i

def key (p : Pat) :=
  (List.ofFn fun i : I => 3*(p.ret i).val + (p.r[i.val]?.getD 0)%3).foldr
    (fun z acc => 32*acc+z) 0

def ok (w : Nat) : Bool :=
  ((List.range 8).map (fun i => get w i)).sum % 3 != 0 ||
    table.any (fun p => w == key p)

def walk : Nat → List Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, _, w => ok w
  | n+1, src, dst, m, w =>
    let i := pick m src
    dst.all fun j => [0,1,2].all fun t =>
      glue m i j t fun m =>
        walk n (src.erase i) (dst.erase j) m (put w i (3*j+t))

def verified := walk 8 (List.range 8) (List.range 8) start 0

end Bilinear.Check
