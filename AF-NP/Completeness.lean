import WiringTime
import SiteTime
import PrintTime
import MemberUniform
import CircuitTime
import NetVerifier

/-!
The uniform many-one theorem. The output of every reduction below is
a single table. A solution, partition or bound on genus is never passed
to the decision predicate. No complexity assumption on 3-SAT is needed.
-/
namespace TreeTime
open Reduction
variable {X Y Z : Type} {e : X → D} {d : Y → D} {c : Z → D}
  {L : X → Prop} {K : Y → Prop} {J : Z → Prop}

/-- One fixed finite program computes the map on every encoded input. -/
def ManyOne (e : X → D) (L : X → Prop) (d : Y → D) (K : Y → Prop) :=
  ∃ f : X → Y, P e (fun x => d (f x)) ∧ ∀ x, L x ↔ K (f x)

theorem ManyOne.trans (h : ManyOne e L d K) (g : ManyOne d K c J) :
    ManyOne e L c J := by
  obtain ⟨f,hf,a⟩ := h
  obtain ⟨k,hk,b⟩ := g
  exact ⟨k ∘ f,hk.pull f hf,fun x => (a x).trans (b (f x))⟩

theorem ManyOne.pullback (h : ManyOne e L d K) (g : NP d K) : NP e L := by
  obtain ⟨f,hf,a⟩ := h
  obtain ⟨k,hk,b⟩ := g
  exact ⟨k ∘ f,hk.pull f hf,fun x => (a x).trans (b (f x))⟩

theorem ManyOne.cost (h : ManyOne e L d K) :
    ∃ (p : Prog) (b k : Nat) (f : X → Y), ∀ x,
      p.eval (e x) = d (f x) ∧ (L x ↔ K (f x)) ∧
      p.cost (e x) + (d (f x)).size ≤ b * ((e x).size + 1)^k := by
  obtain ⟨f,⟨p,hp⟩,ok⟩ := h
  obtain ⟨b,k,bound⟩ := p.polynomial
  exact ⟨p,b,k,f,fun x => ⟨hp x,ok x,by simpa only [hp] using bound (e x)⟩⟩

def Hard (d : Y → D) (K : Y → Prop) :=
  ∀ {A : Type} (src : A → D) (lang : A → Prop), NP src lang → ManyOne src lang d K

def NPComplete (d : Y → D) (K : Y → Prop) := NP d K ∧ Hard d K

private theorem agree (a : Graph) (w : GraphSlots.Wiring a.g)
    (k : Key (GraphSlots.Site w.short)) :
    (a.chart w k).target = target a.l w := by
  classical
  let T (d : DecidableEq (GraphSlots.Site w.short)) : Target :=
    let z := a.chart w k
    ⟨(z.chart.cover z.l).xs.length,
      List.length_pos_of_mem ((z.chart.cover z.l).all (.A z.a)),
      @Lift.Chart.output z.I d z.chart z.l z.a z.full⟩
  exact congrArg T (Subsingleton.elim _ _)

theorem graph_reduction (a : X → Graph) (h : P e (fun x => (a x).code)) :
    ∃ t : X → Target, P e (fun x => D.table (tableEntries (t x))) ∧
      ∀ x, (t x).degree ≤ limit (a x).l.xs.length ∧
        (GraphSlots.Colourable (a x).g ↔ Member (tableEntries (t x))) := by
  obtain ⟨w,hw⟩ := wiring_time a h
  obtain ⟨k,hk⟩ := chart_time a w h hw
  let z (x) := (a x).chart (w x) (k x)
  refine ⟨fun x => (z x).target,print_time z hk,?_⟩
  intro x
  have eq : (z x).target = target (a x).l (w x) := agree (a x) (w x) (k x)
  dsimp only
  rw [eq]
  obtain ⟨size,ok⟩ := forEveryWiring (a x).l (w x)
  exact ⟨size,ok.trans (member_print _).symm⟩

theorem cnf_reduction (f : X → CNF) (h : P e (fun x => (f x).code)) :
    ManyOne e (fun x => GraphSAT.Sat (f x).f) D.table Member := by
  obtain ⟨a,ha,iff⟩ := graph_time f h
  obtain ⟨t,ht,ok⟩ := graph_reduction a ha
  exact ⟨fun x => tableEntries (t x),ht,fun x => (iff x).trans (ok x).2⟩

theorem table_np : NP D.table Member := (NP_iff _ _).mpr table_formula

theorem table_hard : Hard D.table Member := by
  intro A src lang np
  obtain ⟨f,h,ok⟩ := (NP_iff _ _).mp np
  obtain ⟨g,hg,corr⟩ := cnf_reduction f h
  exact ⟨g,hg,fun x => (ok x).trans (corr x)⟩

theorem table_complete : NPComplete D.table Member := ⟨table_np,table_hard⟩

/-- The time and output length bounds concern the very program which
computes the reducing map. The target equation uses the physical cycle. -/
theorem table_cost (h : NP e L) :
    ∃ (p : Prog) (b k : Nat) (f : X → List Nat), ∀ x,
      p.eval (e x) = D.table (f x) ∧
      (L x ↔ ∃ n : Nat, 0 < n ∧ ∃ R : Lift.Perm (Fin n),
        f x = List.ofFn (fun i => (R.f (R.f (Lift.physical (R.f i)))).val)) ∧
      p.cost (e x) + (D.table (f x)).size ≤ b * ((e x).size + 1)^k :=
  (table_hard e L h).cost

#print axioms graph_reduction
#print axioms cnf_reduction
#print axioms table_np
#print axioms table_hard
#print axioms table_complete
#print axioms table_cost
end TreeTime
