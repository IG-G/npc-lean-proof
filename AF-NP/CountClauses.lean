import CountBase
import NPTime
import GraphTime

/-!
Use the three clauses of each gate with a fixed literal order.
The two rows with repeated output literals start with those literals.
Consequently each valid wire assignment forces the auxiliary bit in
every pair of not-all-equal tests, including the first NAND clause.
-/
namespace Count
open GraphSAT GraphSAT.Pos TreeTime CircuitSAT

def flipRow : Pos → Pos → Pos
  | left => id
  | mid | right => three right mid left

def formula (a : Net) : CNF :=
  { a.cnf with f := fun q j => a.network.formula q (flipRow q.2 j) }

private theorem row_code (a : Net) (q : a.G × Pos) :
    (if decide ((a.cnf.q q).snd = Key.pos left) then a.cnf.row q else
      D.pair (a.cnf.row q).snd.snd (.pair (a.cnf.row q).snd.fst (a.cnf.row q).fst)) =
      (formula a).row q := by
  obtain ⟨g,i⟩ := q
  cases i <;> rfl

theorem formula_time {X : Type} {e : X → D} (a : X → Net)
    (h : P e (fun x => (a x).code)) : P e (fun x => (formula (a x)).code) := by
  have emit := Net.emit a h
  apply P.pair emit.fst
  refine P.map (fun x => (a x).cnf.clauses.xs)
    (fun x q => .pair ((a x).cnf.q q) ((a x).cnf.row q))
    (fun x q => .pair ((a x).cnf.q q) ((formula (a x)).row q)) emit.snd ?_
  intro Y r u i _ hi
  apply P.pair hi.fst
  let rev := hi.snd.snd.snd.pair (hi.snd.snd.fst.pair hi.snd.fst)
  exact ((hi.fst.snd.eq (P.const u (Key.pos left))).cond hi.snd rev).cast
    (fun y => row_code (a (r y)) (i y))

private theorem flip_iff {V : Type} (s : V → Bool) (row : Pos → V × Bool) (i : Pos) :
    Gate.Satisfied s row ↔ Gate.Satisfied s (fun j => row (flipRow i j)) := by
  cases i <;> simp only [Gate.Satisfied, flipRow, id, three, or_comm, or_assoc]

theorem formula_correct (a : Net) (s : a.V → Bool) :
    a.network.Holds s ↔ ∀ q, Gate.Satisfied s ((formula a).f q) := by
  rw [Network.assignment]
  exact ⟨fun h q => (flip_iff s _ q.2).mp (h q), fun h q => (flip_iff s _ q.2).mpr (h q)⟩

/-- In the first NAND row, unequal inputs force a true output and
therefore a false third literal. All other rows repeat a literal. -/
private theorem restricted {V : Type} (s : V → Bool) (g : Gate V) (h : g.Holds s) (i : Pos) :
    let b j := evalLit s (g.clauses i (flipRow i j))
    b left = b mid ∨ b right = false := by
  cases g with
  | pin x b => exact Or.inl rfl
  | nand x y z =>
    cases i
    · change s z = !(s x && s y) at h
      simp only [Gate.clauses, flipRow, id, three, evalLit, h]
      cases s x <;> cases s y <;> decide
    · exact Or.inl rfl
    · exact Or.inl rfl

private theorem forced_aux (x y z t : Bool) :
    x = y ∨ z = false → nae (three x y t) → nae (three (!t) z false) → aux x y = t := by
  unfold nae
  cases x <;> cases y <;> cases z <;> cases t <;> decide

private def extend (a : Net) (s : a.V → Bool) : Name (formula a).V (formula a).Q → Bool
  | .inl v => s v
  | .inr q => aux (evalLit s ((formula a).f q left)) (evalLit s ((formula a).f q mid))

private theorem from_tests (a : Net) (s : Name (formula a).V (formula a).Q → Bool)
    (h : ∀ q, nae (values (formula a).f s q)) :
    a.network.Holds (fun v => s (.inl v)) := by
  apply (formula_correct a _).mpr
  intro q
  exact clause_elim _ _ _ (s (.inr q)) (h (q,false)) (h (q,true))

private theorem to_tests (a : Net) (s : Labellings a) :
    ∀ q, nae (values (formula a).f (extend a s.val) q) := by
  rintro ⟨q,b⟩
  have pair := clause_intro _ _ _ ((formula_correct a _).mp s.property q)
  cases b
  · exact pair.1
  · exact pair.2

/-- Every gate-consistent labelling has exactly one extension by the
auxiliary names of the CNF, with no restriction on the network topology. -/
def testsIso (a : Net) :
    Iso {s : Name (formula a).V (formula a).Q → Bool // ∀ q, nae (values (formula a).f s q)}
      (Labellings a) where
  toFun s := ⟨fun v => s.val (.inl v), from_tests a _ s.property⟩
  invFun s := ⟨extend a s.val,to_tests a s⟩
  left s := by
    apply Subtype.ext
    funext j
    rcases j with v | ⟨g,i⟩
    · rfl
    · have h := from_tests a _ s.property g
      exact forced_aux _ _ _ _ (restricted _ _ h i)
        (s.property ((g,i),false)) (s.property ((g,i),true))
  right _ := rfl

#print axioms formula_time
#print axioms formula_correct
#print axioms testsIso
end Count
