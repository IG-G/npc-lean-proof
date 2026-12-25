import PrefixScan

/-!
A second interpreter over bit streams. Its input, intermediate values
and output are lists of bits. The numeric component records work only.
A list traversal uses the input length as fuel, reading one prefix at
a time. The machine never needs the value of a coded integer.
-/
namespace TreeTime.BitRun
open Prefix
abbrev Bits := List Bool

def pair (a b : Bits) : Bits := true :: (a ++ b)
def boolean (b : Bool) : Bits := if b then [true,false,false] else [false]

private theorem pair_bits (a b : D) : pair a.bits b.bits = (D.pair a b).bits := rfl
private theorem boolean_bits (b : Bool) : boolean b = (D.bit b).bits := by cases b <;> rfl

private def fields : Bits → (Bits × Bits) × Nat
  | true :: xs => split xs
  | _ => (([false],[false]),1)

private theorem read_fields (a : D) :
    (fields a.bits).1 = (a.fst.bits,a.snd.bits) ∧ (fields a.bits).2 ≤ 8*a.size+8 := by
  cases a with
  | nil => exact ⟨rfl,by decide⟩
  | pair a b =>
    rw [D.bits,fields,split_bits,split_exact]
    simp; omega

private theorem eq_bits (a b : D) :
    (Prefix.compare a.bits b.bits).1.1 = decide (a = b) := by
  rw [compare_ok]
  by_cases h : a = b
  · simp [h]
  · have ne : a.bits ≠ b.bits := fun e => h (D.bits_inj e)
    simp [ne,h]

private theorem compare_le (a b : D) :
    (Prefix.compare a.bits b.bits).2 ≤ 8*(a.size+b.size)+8 := by
  simpa only [D.bits_length] using Prefix.compare_cost a.bits b.bits

private def clip (y cap : Bits) : Bits :=
  if (Prefix.compare y cap).1.2 then y else [false]

private theorem clip_bits (y cap : D) : clip y.bits cap.bits = (cap.clip y).bits := by
  simp only [clip,compare_ok,D.bits_length,D.clip]
  by_cases h : y.size ≤ cap.size <;> simp [h,D.bits]

def collect (body : Bits → Bits × Nat) (x : Bits) : Nat → Bits → Bits × Nat
  | fuel+1, true :: stream =>
    let head := split stream
    let a := pair x head.1.1
    let y := body a
    let z := collect body x fuel head.1.2
    (pair y.1 z.1, y.2 + z.2 + head.2 + a.length + y.1.length + 3)
  | _, _ => ([false],1)

def iterate (step : Bits → Bits × Nat) (x cap : Bits) : Nat → Bits → Bits → Bits × Nat
  | fuel+1, true :: stream, state =>
    let head := split stream
    let a := pair x (pair head.1.1 state)
    let y := step a
    let z := iterate step x cap fuel head.1.2 (clip y.1 cap)
    (z.1, y.2 + z.2 + head.2 + a.length + cap.length + y.1.length +
      (Prefix.compare y.1 cap).2 + 4)
  | _, _, state => (state,1)

/-- The representation invariant and a constant-factor bound are proved
together, so the cost is that of the program producing this very stream. -/
def Sim (r : D × Nat) (b : Bits × Nat) :=
  b.1 = r.1.bits ∧ b.2 ≤ 32*r.2

private theorem collect_ok (body : D → D × Nat) (f : Bits → Bits × Nat)
    (h : ∀ a, Sim (body a) (f a.bits)) (x : D) (l : List D)
    (fuel : Nat) (le : l.length ≤ fuel) :
    Sim (Prog.mapRun body x l) (collect f x.bits fuel (D.list l).bits) := by
  induction l generalizing fuel with
  | nil => cases fuel <;> exact ⟨rfl,by change 1 ≤ 32*1; decide⟩
  | cons i l ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      obtain ⟨hy,cy⟩ := h (.pair x i)
      obtain ⟨hz,cz⟩ := ih k (Nat.le_of_succ_le_succ le)
      rw [D.list,D.bits,collect,split_bits,split_exact,pair_bits]
      simp only [Sim,Prog.mapRun,hy,hz,D.bits_length,D.size,pair_bits]
      exact ⟨trivial,by omega⟩

private theorem iterate_ok (step : D → D × Nat) (f : Bits → Bits × Nat)
    (h : ∀ a, Sim (step a) (f a.bits)) (x cap : D) (l : List D) (s : D)
    (fuel : Nat) (le : l.length ≤ fuel) :
    Sim (Prog.foldRun step x cap l s)
      (iterate f x.bits cap.bits fuel (D.list l).bits s.bits) := by
  induction l generalizing fuel s with
  | nil => cases fuel <;> exact ⟨rfl,by change 1 ≤ 32*1; decide⟩
  | cons i l ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      let a := D.pair x (.pair i s)
      obtain ⟨hy,cy⟩ := h a
      obtain ⟨hz,cz⟩ := ih (cap.clip (step a).1) k (Nat.le_of_succ_le_succ le)
      have cmp := compare_le (step a).1 cap
      rw [D.list,D.bits,iterate,split_bits,split_exact,pair_bits,pair_bits]
      simp only [a] at hy hz cy cz cmp
      simp only [Sim,Prog.foldRun,hy,hz,clip_bits,D.bits_length,D.size]
      exact ⟨trivial,by omega⟩

/-- Direct interpretation on streams. Only the finite program and
the input bits are supplied. Work accounting never controls a branch. -/
def run : Prog → Bits → Bits × Nat
  | .arg, x => (x,x.length + 1)
  | .nil, _ => ([false],1)
  | .pair a b, x =>
    let u := run a x
    let v := run b x
    (pair u.1 v.1,u.2 + v.2 + u.1.length + v.1.length + 1)
  | .fst a, x =>
    let u := run a x
    let s := fields u.1
    (s.1.1,u.2 + s.2 + 1)
  | .snd a, x =>
    let u := run a x
    let s := fields u.1
    (s.1.2,u.2 + s.2 + 1)
  | .eq a b, x =>
    let u := run a x
    let v := run b x
    let t := Prefix.compare u.1 v.1
    (boolean t.1.1,u.2 + v.2 + t.2 + 4)
  | .branch c yes no, x =>
    let u := run c x
    let t := Prefix.compare u.1 [true,false,false]
    let v := if t.1.1 then run yes x else run no x
    (v.1,u.2 + v.2 + t.2 + 4)
  | .comp g f, x =>
    let u := run f x
    let v := run g u.1
    (v.1,u.2 + v.2 + u.1.length + 1)
  | .map xs body, x =>
    let u := run xs x
    let v := collect (run body) x u.1.length u.1
    (v.1,u.2 + u.1.length + v.2 + 1)
  | .fold xs init cap step, x =>
    let u := run xs x
    let v := run init x
    let w := run cap x
    let z := iterate (run step) x w.1 u.1.length u.1 v.1
    (z.1,u.2 + u.1.length + v.2 + v.1.length + w.2 + w.1.length + z.2 + 1)

theorem simulation (p : Prog) (x : D) : Sim (p.run x) (run p x.bits) := by
  induction p generalizing x with
  | arg => simp [Sim,run,Prog.run]; omega
  | nil => exact ⟨rfl,by change 1 ≤ 32*1; decide⟩
  | pair a b ha hb =>
    obtain ⟨v,hv⟩ := ha x
    obtain ⟨w,hw⟩ := hb x
    simp only [Sim,run,Prog.run,v,w,pair_bits,D.bits_length]
    exact ⟨trivial,by omega⟩
  | fst a ha | snd a ha =>
    obtain ⟨v,hv⟩ := ha x
    obtain ⟨t,ht⟩ := read_fields (a.run x).1
    simp only [Sim,run,Prog.run,v,t]
    exact ⟨trivial,by omega⟩
  | eq a b ha hb =>
    obtain ⟨v,hv⟩ := ha x
    obtain ⟨w,hw⟩ := hb x
    have := compare_le (a.run x).1 (b.run x).1
    simp only [Sim,run,Prog.run,v,w,eq_bits,boolean_bits]
    exact ⟨trivial,by omega⟩
  | branch c a b hc ha hb =>
    obtain ⟨t,ht⟩ := hc x
    have cmp := compare_le (c.run x).1 (D.bit true)
    have h := eq_bits (c.run x).1 (D.bit true)
    change (Prefix.compare _ [true,false,false]).1.1 = _ at h
    change (Prefix.compare _ [true,false,false]).2 ≤ 8*((c.run x).1.size+3)+8 at cmp
    simp only [Sim,run,Prog.run,t,h]
    by_cases test : (c.run x).1 = D.bit true
    · obtain ⟨v,hv⟩ := ha x
      rw [ite_eq_left (decide_eq_true test),ite_eq_left test]
      exact ⟨v,by omega⟩
    · obtain ⟨v,hv⟩ := hb x
      rw [ite_eq_right (mt of_decide_eq_true test),ite_eq_right test]
      exact ⟨v,by omega⟩
  | comp g f hg hf =>
    obtain ⟨v,hv⟩ := hf x
    obtain ⟨w,hw⟩ := hg (f.run x).1
    simp only [Sim,run,Prog.run,v,w,D.bits_length]
    exact ⟨trivial,by omega⟩
  | map xs body hx hb =>
    obtain ⟨v,hv⟩ := hx x
    have ok := collect_ok _ _ hb x (xs.run x).1.items _ (xs.run x).1.items_length
    rw [D.list_items] at ok
    simp only [Sim,run,Prog.run,v,D.bits_length]
    exact ⟨ok.1,by have := ok.2; omega⟩
  | fold xs init cap step hx hi hc hs =>
    obtain ⟨v,hv⟩ := hx x
    obtain ⟨a,ha⟩ := hi x
    obtain ⟨b,hb⟩ := hc x
    have ok := iterate_ok _ _ hs x (cap.run x).1 (xs.run x).1.items (init.run x).1
      _ (xs.run x).1.items_length
    rw [D.list_items] at ok
    simp only [Sim,run,Prog.run,v,a,b,D.bits_length]
    exact ⟨ok.1,by have := ok.2; omega⟩

theorem value (p : Prog) (x : D) : (run p x.bits).1 = (p.eval x).bits :=
  (simulation p x).1.trans (congrArg D.bits (p.run_value x))

theorem work (p : Prog) (x : D) : (run p x.bits).2 ≤ 32 * p.cost x :=
  (simulation p x).2

#print axioms simulation
#print axioms value
#print axioms work

end TreeTime.BitRun
