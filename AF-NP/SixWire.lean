import SixCode

/-! Stamps give the index of the end of the current row, together
with the remaining distance to that end. -/
namespace Six.Check

def start : Nat := 82630413707486363062620402228278299090525137781442932785104011090335860214626997662211618112514491997846085199035424149020326333248532709789858692446760227201057692920860774

abbrev Stamp := Nat × Nat

def Before (x y : Stamp) := x.1 = y.1 ∧ y.2 ≤ x.2

structure Lab where
  src : Nat → Stamp
  dst : Nat → Stamp
  entry : ∀ i, 36 ≤ i → i < 48 → (dst i).1 = i
  terminal : ∀ i, 36 ≤ i → i < 48 → (src i).1 = i

def Wire (L : Lab) (n : Nat) : Prop :=
  (∀ i, i < 48 → get n i < 48 ∧ Before (L.dst (get n i)) (L.src i)) ∧
  (∀ j, j < 48 → get n (48+j) < 48 ∧ Before (L.dst j) (L.src (get n (48+j))))

def Step (L : Lab) (i j : Nat) : Prop :=
  (L.src i).1 = (L.dst j).1 ∧ (L.dst j).2 < (L.src i).2

def Edges (L : Lab) (s : I → I) (d : Vec) : Prop :=
  ∀ (i : I) (b : Fin 3),
    Step L (3*i.val+b.val) (3*(s i).val+(b.val+d i)%3)

end Six.Check
