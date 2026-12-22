import ProfileTimeRoutingLengths

/-! Generate singleton strings and attach both arrows. The last site
of each string points to its public head. Every other site on that
string points to the next index in both permutations. -/
namespace Count.Profile.Routing.Runtime.System
open TreeTime

variable (s : System) (len : s.ports.A → Nat)

def stringKey : Key (StringSite len) where
  code i := .pair (s.ports.k i.1) (.num i.2.val)
  inj := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    obtain ⟨e,f⟩ := TreeTime.D.pair.inj eq
    have : i = j := s.ports.k.inj e
    subst j
    have : u = v := Fin.ext (TreeTime.D.num_inj f)
    subst v
    rfl

def strings : Space := ⟨_,s.stringKey len,stringCover s.ports.l len⟩
def dom : Space := add s.sites (s.strings len)
def labelKey := s.lk.sum (s.stringKey len)

def row (i : Domain s.sites.A len) : TreeTime.D :=
  .pair ((s.dom len).k (s.c.thH len i))
    (.pair ((s.dom len).k (s.c.thJ len i)) (s.labelKey len (s.c.label len i)))

variable {X : Type} {e : X → TreeTime.D} (b : X → System) (l : ∀ x, (b x).ports.A → Nat)

theorem strings_time (h : P e (fun x => (b x).code))
    (hl : P e (fun x => (b x).ports.tab fun p => .num (l x p))) :
    P e (fun x => ((b x).strings (l x)).code) := by
  simp only [strings,Space.code,Key.pack,stringCover,List.map_flatMap,List.map_map]
  apply P.flatMap (fun x => (b x).ports.l.xs) (fun x => (b x).ports.k.code) _ (ports_time b h)
  intro Y r d i hd hi
  have n := P.get (fun y => (b (r y)).ports) (fun y p => .num (l (r y) p))
    i (hl.pull r hd) hi
  exact P.map (fun y => List.finRange (l (r y) (i y) + 1))
    (fun _ j => .num j.val) _ n.succ.range (fun g _ _ hg hj => (hi.pull g hg).pair hj)

theorem dom_time (h : P e (fun x => (b x).code))
    (hl : P e (fun x => (b x).ports.tab fun p => .num (l x p))) :
    P e (fun x => ((b x).dom (l x)).code) :=
  add_time _ _ (sites_time b h) (strings_time b l h hl)

private theorem enter_time :
    P.Each e (fun x => (b x).sites.k.sum (b x).ports.k)
      (fun x i => ((b x).dom (l x)).k (enter (l x) i)) := by
  apply P.Each.sum
  · exact P.Each.intro (fun _ _ _ _ hi => hi.tag false)
  · exact P.Each.intro (fun _ d _ _ hi => (hi.pair (P.const d (.num 0))).tag true)

private theorem next_time (i : ∀ x, StringSite (l x))
    (f : ∀ x, (b x).sites.A → (b x).sites.A ⊕ (b x).ports.A)
    (head : ∀ x, (b x).ports.A → (b x).sites.A)
    (hl : P e (fun x => (b x).ports.tab fun p => .num (l x p)))
    (hi : P e (fun x => (b x).stringKey (l x) (i x)))
    (hh : P e (fun x => (b x).sites.k (head x (i x).1))) :
    P e (fun x => ((b x).dom (l x)).k (thread (l x) (f x) (head x) (.inr (i x)))) := by
  have n := P.get (fun x => (b x).ports) (fun x p => .num (l x p)) (fun x => (i x).1)
    hl hi.fst
  have j : P e (fun x => TreeTime.D.num (i x).2.val) := hi.snd
  refine ((j.eq n).cond (hh.tag false) ((hi.fst.pair j.succ).tag true)).cast ?_
  intro x
  cases i x with
  | mk p k =>
    by_cases h : k.val < l x p
    · have ne : TreeTime.D.num k.val ≠ TreeTime.D.num (l x p) :=
        fun e => (Nat.ne_of_lt h) (TreeTime.D.num_inj e)
      simp only [thread,h,dite_eq_left,decide_eq_true_eq,ne,ite_false]
      rfl
    · have eq : k.val = l x p := by omega
      simp only [thread,Nat.lt_irrefl,decide_eq_true_eq,eq,ite_true]
      rfl

theorem row_time (h : P e (fun x => (b x).code))
    (hl : P e (fun x => (b x).ports.tab fun p => .num (l x p))) :
    P.Each e (fun x => ((b x).dom (l x)).k) (fun x => (b x).row (l x)) := by
  apply P.Each.sum (fun x => (b x).sites.k) (fun x => (b x).stringKey (l x))
  · apply P.Each.intro
    intro Y r d i hd hi
    have u := site_time (b ∘ r) (h.pull r hd) i hi
    have ent := enter_time (e := e) b l
    exact (ent.call r (fun y => (b (r y)).c.H (i y)) hd u.fst).pair
      ((ent.call r (fun y => (b (r y)).c.J (i y)) hd u.snd.fst).pair (u.snd.snd.tag false))
  · apply P.Each.intro
    intro Y r d i hd hi
    have u := port_time (b ∘ r) (h.pull r hd) (fun y => (i y).1) hi.fst
    have v := next_time (e := d) (b ∘ r) (fun y => l (r y)) i
    exact (v (fun y => (b (r y)).c.H) (fun y => (b (r y)).c.headH) (hl.pull r hd) hi
      u.fst).pair ((v (fun y => (b (r y)).c.J) (fun y => (b (r y)).c.headJ)
        (hl.pull r hd) hi u.snd).pair (hi.tag true))

#print axioms row_time
end Count.Profile.Routing.Runtime.System
