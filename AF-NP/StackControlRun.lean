import StackControl
import StackLang

/-! Compile source commands into finite control. The highest stack index
depends on the syntax alone. Throughout the induction, the containing
machine and the continuation may be arbitrary. -/
namespace TreeTime.Stack.Control

def bound : Cmd → Nat
  | .skip => 0
  | .push i _ | .pop i => i
  | .seq a b | .choice a b => max (bound a) (bound b)
  | .cond i _ a b => max i (max (bound a) (bound b))
  | .loop i _ a => max i (bound a)

def slot (k i : Nat) : Reg k := ⟨min i k,Nat.lt_succ_of_le (Nat.min_le_right i k)⟩

def test (k i : Nat) (o : Option Bool) (x : Tops k) := decide (x (slot k i) = o)

def build (k : Nat) : Cmd → Code k
  | .skip => Code.issue .nop
  | .push i b => Code.issue (.push (slot k i) b)
  | .pop i => Code.issue (.pop (slot k i))
  | .seq a b => (build k a).seq (build k b)
  | .cond i o a b => (build k a).branch (build k b) (fun x _ => test k i o x)
  | .loop i o a => (build k a).loop (test k i o)
  | .choice a b => (build k a).branch (build k b) (fun _ z => z)

theorem determined (k : Nat) (c : Cmd) (h : c.Det) : (build k c).Det := by
  induction c with
  | skip | push | pop => exact Code.det_issue _
  | seq a b ha hb => exact Code.det_seq _ _ (ha h.1) (hb h.2)
  | cond i o a b ha hb => exact Code.det_branch _ _ _ (ha h.1) (hb h.2)
  | loop i o a ha => exact Code.det_loop _ _ (ha h)
  | choice => exact False.elim h

variable {k i : Nat} {S : Type} {m : Machine k S}

def project (k : Nat) (s : Store) : Bank k := fun j => s j.val

theorem read (le : i ≤ k) (s : Store) (o : Option Bool) :
    test k i o (tops (project k s)) = decide ((s i).head? = o) := by
  simp only [test,tops,project,slot,Nat.min_eq_left le]

theorem pushed (le : i ≤ k) (s : Store) (b : Bool) :
    (Op.push (slot k i) b).apply (project k s) = project k (put s i (b :: s i)) := by
  funext j
  have eq : j = slot k i ↔ j.val = i := by
    rw [Fin.ext_iff]; simp only [slot,Nat.min_eq_left le]
  simp only [Op.apply,eq,project,put]
  simp only [slot,Nat.min_eq_left le]

theorem popped (le : i ≤ k) (s : Store) :
    (Op.pop (slot k i)).apply (project k s) = project k (put s i (s i).tail) := by
  funext j
  have eq : j = slot k i ↔ j.val = i := by
    rw [Fin.ext_iff]; simp only [slot,Nat.min_eq_left le]
  simp only [Op.apply,eq,project,put]
  simp only [slot,Nat.min_eq_left le]

theorem append {p q r : S} {x y z : Bank k} {a b : Nat}
    (h : m.Steps p x q y a) (g : m.Steps q y r z b) :
    m.Steps p x r z (a+b) := by
  induction h with
  | refl => simpa
  | cons bit live _ ih =>
    rw [Nat.succ_add]
    exact .cons bit live (ih g)

namespace Place
variable {a b : Code k} {op : Op k} {c : Tops k → Bool → Bool} {d : Tops k → Bool}
  {x y : Bank k} {q r : S} {n : Nat}

theorem one (p : Place (Code.issue op) m) (x : Bank k) :
    m.Steps p.entry x p.exit (op.apply x) 1 := by
  apply Machine.Steps.cons (s := p.entry) false (p.active _)
  simp only [Machine.next,p.issue_step]
  exact .refl _ _

theorem branch (p : Place (a.branch b c) m) (z : Bool)
    (tail : m.Steps (if c (tops x) z then p.yes.entry else p.no.entry) x q y n) :
    m.Steps p.entry x q y (n+1) := by
  apply Machine.Steps.cons (s := p.entry) z (p.active _)
  simpa only [Machine.next,p.branch_step,Op.apply] using tail

theorem testLoop (p : Place (a.loop d) m)
    (tail : m.Steps (if d (tops x) then p.exit else p.body.entry) x q y n) :
    m.Steps p.entry x q y (n+1) := by
  apply Machine.Steps.cons (s := p.entry) false (p.active _)
  simpa only [Machine.next,p.loop_step,Op.apply] using tail

end Place

theorem forward {c : Cmd} {s t : Store} {n : Nat} (h : Exec c s t n) :
    bound c ≤ k → ∀ p : Place (build k c) m,
      m.Steps p.entry (project k s) p.exit (project k t) n := by
  induction h <;> simp only [bound,Nat.max_le,build] <;> intro le p
  case skip => exact p.one _
  case push i b s => rw [← pushed le]; exact p.one _
  case pop i s => rw [← popped le]; exact p.one _
  case seq _ _ h1 h2 => exact append (h1 le.1 p.left) (h2 le.2 p.right)
  case yes eq _ ih =>
    apply p.branch false
    rw [read le.1,ite_eq_left (decide_eq_true eq)]
    exact ih le.2.1 p.yes
  case no ne _ ih =>
    apply p.branch false
    rw [read le.1,ite_eq_right (fun k => ne (of_decide_eq_true k))]
    exact ih le.2.2 p.no
  case done eq =>
    apply p.testLoop
    rw [read le.1,ite_eq_left (decide_eq_true eq)]
    exact .refl _ _
  case more ne _ _ h1 h2 =>
    apply p.testLoop
    rw [read le.1,ite_eq_right (fun k => ne (of_decide_eq_true k))]
    exact append (h1 le.2 p.body) (h2 (Nat.max_le.mpr le) p)
  case left _ ih => exact p.branch true (ih le.1 p.yes)
  case right _ ih => exact p.branch false (ih le.2 p.no)

#print axioms determined
#print axioms forward
end TreeTime.Stack.Control
