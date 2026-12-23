import SixBase

/-! Six-bit fields store one of 36 destination and phase choices per marker. -/
namespace Six.Check

def get (m i : Nat) := (m >>> (6*i)) &&& 63

def put (m i x : Nat) := m ^^^ ((get m i ^^^ x) <<< (6*i))

def label (p : Pat) (i : I) := 3*(p.ret i).val + (p.r[i.val]?.getD 0)%3

def key (p : Pat) :=
  (List.ofFn (id : I → I)).foldr (fun i acc => put acc i.val (label p i)) 0

end Six.Check
