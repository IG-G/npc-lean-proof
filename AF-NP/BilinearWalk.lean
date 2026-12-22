import BilinearSites
import BilinearTable

/-! A departure is indexed after the possible jump. A row is complete
at its first phase-zero arrival at a marker. -/
namespace Bilinear

def afterJump (i : I) (b : Fin 3) : I := if b = 1 then i else mate i

def rowOK (s : I → I) (d : Vec) (last : I) : I → Fin 3 → List Nat → Bool
  | _, _, [] => false
  | a, b, j :: rest =>
    let e := b + Fin.ofNat 3 (d a)
    a.val == j && (if e = 0 then s a == last && rest.isEmpty
      else rowOK s d last (afterJump (s a) e) e rest)

def Rows (p : Pat) (q : Vec) : Prop :=
  ∀ i : I, rowOK p.ret (p.seg q) (nextM i) (mate i) 0 (p.rows[i.val]?.getD []) = true

variable {A : Type}

def hop (C T : A → A) (v : A × Fin 3) :=
  (T (if v.2 = 1 then v.1 else C v.1), v.2 + 1)

def Way (f : A × Fin 3 → A × Fin 3) (m : I → A)
    (x y : A × Fin 3) (l : Nat) : Prop :=
  0 < l ∧ iter f l x = y ∧
  ∀ j, 0 < j → j < l → ∀ u, iter f j x ≠ (m u, 0)

end Bilinear
