import SixWire
import SixTrips

/-! Initial lookup slots for actual phase walks. Arrivals carry their
remaining distance to the next physical row end. A phase-zero arrival
at a marker has zero distance, while the corresponding departure starts
a new row. The slots at 36 through 47 separate these two events. -/
namespace Six.Check

private def packed (i : I) (b : Fin 3) := 3 * i.val + b.val

private theorem bounds_start :
    ∀ j : Fin 96, get start j.val < 48 := by decide +kernel

private theorem reverse_start :
    ∀ j : Fin 48, get start (get start (48+j.val)) = j.val := by decide +kernel

private theorem terminal_start :
    ∀ i : Fin 48, 36 ≤ i.val → get start i.val = 3*(i.val-36) := by decide +kernel

private theorem departure_start :
    ∀ (i : I) (b : Fin 3), get start (packed i b) =
      if b = 0 then 36 + (nextM (afterJump i b)).val else packed (afterJump i b) b := by
  decide +kernel

private def prevM (n : Nat) : I := Fin.ofNat 12 (n+11)

private theorem prev_next : ∀ i, prevM (36 + (nextM i).val) = i := by decide

private def arrivals (dest : I → Fin 3 → I) (len : I → Fin 3 → Nat)
    (n : Nat) : Stamp :=
  if n < 36 then
    let i := Fin.ofNat 12 (n / 3)
    let b := Fin.ofNat 3 n
    if b = 0 then (36 + i.val, 0) else (36 + (dest i b).val, len i b)
  else (n, len (prevM n) 0)

private theorem arrive (dest : I → Fin 3 → I) (len : I → Fin 3 → Nat)
    (i : I) (b : Fin 3) :
    arrivals dest len (packed i b) =
      if b = 0 then (36 + i.val, 0) else (36 + (dest i b).val, len i b) := by
  have lt : packed i b < 36 := by unfold packed; omega
  have hi : Fin.ofNat 12 (packed i b / 3) = i := by
    apply Fin.ext
    simp only [Fin.val_ofNat,packed]
    omega
  have hb : Fin.ofNat 3 (packed i b) = b := by
    apply Fin.ext
    simp only [Fin.val_ofNat,packed]
    omega
  simp only [arrivals,ite_eq_left lt,hi,hb]

private def labels (dest : I → Fin 3 → I) (len : I → Fin 3 → Nat) : Lab where
  src i := arrivals dest len (get start i)
  dst := arrivals dest len
  entry i lo _ := by simp only [arrivals,ite_eq_right (Nat.not_lt_of_ge lo)]
  terminal i lo hi := by
    have eq := terminal_start ⟨i,hi⟩ lo
    let j : I := ⟨i-36, by omega⟩
    change get start i = packed j 0 at eq
    rw [eq,arrive]
    simp only [↓reduceIte]
    exact Nat.add_sub_of_le lo

private theorem wire_start (dest : I → Fin 3 → I) (len : I → Fin 3 → Nat) :
    Wire (labels dest len) start := by
  refine ⟨fun i _ => ⟨bounds_start ⟨i, by omega⟩, rfl,Nat.le_refl _⟩,?_⟩
  intro j hj
  refine ⟨bounds_start ⟨48+j, by omega⟩,?_⟩
  change Before (arrivals dest len j) (arrivals dest len (get start (get start (48+j))))
  rw [reverse_start ⟨j,hj⟩]
  exact ⟨rfl,Nat.le_refl _⟩

private theorem depart (dest : I → Fin 3 → I) (len : I → Fin 3 → Nat)
    (base : ∀ i, dest i 0 = nextM i) (i : I) (b : Fin 3) :
    (labels dest len).src (packed i b) =
      (36 + (dest (afterJump i b) b).val, len (afterJump i b) b) := by
  change arrivals dest len (get start (packed i b)) = _
  rw [departure_start]
  by_cases h : b = 0
  · subst b
    simp only [↓reduceIte,base,arrivals,prev_next,Nat.not_lt_of_ge (Nat.le_add_right 36 _)]
  · rw [ite_eq_right h, arrive, ite_eq_right h]

private theorem jump_twice : ∀ i b, afterJump (afterJump i b) b = i := by decide

private theorem phase_add (b : Fin 3) (n : Nat) :
    (b + Fin.ofNat 3 n).val = (b.val+n)%3 := by
  simp only [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod]

theorem stamps {A : Type} {T C : Lift.Perm A} {m : I → A} {s : I → I}
    {d e : Vec} (tar : Target C.f m) (ar : Arcs T.f m s d)
    (ax : Arcs (phys C.f T.f) m nextM e) (cov : Covered (phys C.f T.f) m) :
    ∃ L : Lab, Wire L start ∧ Edges L s d := by
  obtain ⟨dest,len,base,_,metric⟩ := distances tar ar ax cov
  refine ⟨labels dest len,wire_start _ _,?_⟩
  intro i b
  let c := b + Fin.ofNat 3 (d i)
  have he := metric (afterJump i b) b
  simp only [jump_twice] at he
  rw [← phase_add]
  change Step (labels dest len) (packed i b) (packed (s i) c)
  unfold Step
  rw [depart dest len base]
  have landing : (labels dest len).dst (packed (s i) c) = _ := arrive dest len (s i) c
  rw [landing]
  have pos := ar.pos i
  by_cases h : c = 0
  · rw [ite_eq_left h] at he
    rw [ite_eq_left h,he.1,he.2]
    exact ⟨rfl,pos⟩
  · rw [ite_eq_right h] at he
    rw [ite_eq_right h,he.1,he.2]
    exact ⟨rfl,Nat.lt_add_of_pos_left pos⟩

#print axioms stamps

end Six.Check
