import BilinearWalk

/-! A compressed row has length three times the physical gap.
A row may visit other markers, but never at phase zero before its
last arrival. The proof uses the actual lengths of all arcs. -/
namespace Bilinear

variable {A : Type}

private theorem fin_add_one (a : Fin 3) (n : Nat) :
    a + Fin.ofNat 3 (n+1) = a + Fin.ofNat 3 n + 1 := by
  rw [show Fin.ofNat 3 (n+1) = Fin.ofNat 3 n + 1 from (Fin.ofNat_add n 1).symm]
  exact (by decide : ∀ i j : Fin 3, i + (j + 1) = i + j + 1) a _

/-- At each marker the jump is chosen by the starting phase of the arc.
All subsequent steps before the next marker use only T. -/
theorem hop_arc {T C : Lift.Perm A} {m : I → A} {s : I → I} {d : Vec}
    (tar : Target C.f m) (ar : Arcs T.f m s d) (i : I) (b : Fin 3) :
    Way (hop C.f T.f) m (m i,b)
      (m (s (afterJump i b)), b + Fin.ofNat 3 (d (afterJump i b)))
      (d (afterJump i b)) := by
  let a := afterJump i b
  have move (n : Nat) (pos : 0 < n) (le : n ≤ d a) :
      iter (hop C.f T.f) n (m i,b) =
        (iter T.f n (m a), b + Fin.ofNat 3 n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [iter,iter,fin_add_one]
      by_cases h : n = 0
      · subst n
        simp only [iter,hop,tar.swap,a,afterJump]
        rw [(by decide : ∀ j : Fin 3, j + Fin.ofNat 3 0 = j) b]
        split <;> rfl
      rw [ih (by omega) (by omega)]
      simp only [hop,tar.fix _ (ar.inside a n (by omega) le),ite_self]
  refine ⟨ar.pos _,?_,?_⟩
  · rw [move _ (ar.pos _) (Nat.le_refl _),ar.stop]
  · intro j hj lt u eq
    rw [move j hj (Nat.le_of_lt lt)] at eq
    exact ar.inside a j hj lt u (congrArg Prod.fst eq)

theorem hop_triple (C T : A → A) (x : A) (n : Nat) :
    iter (hop C T) (3*n) (x,0) = (iter (phys C T) n x,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,iter_add,ih]
    simp only [iter,hop,phys]
    rfl

private theorem hop_phase (C T : A → A) (x : A) (n : Nat) :
    (iter (hop C T) n (x,0)).2 = Fin.ofNat 3 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iter,hop,ih]
    exact Fin.ofNat_add n 1

theorem hop_phys (C T : A → A) (m : I → A) (e : Vec) :
    Arcs (phys C T) m nextM e ↔
      ∀ i, Way (hop C T) m (m i,0) (m (nextM i),0) (3*e i) := by
  constructor
  · intro ar i
    refine ⟨Nat.mul_pos (by decide) (ar.pos i),?_,?_⟩
    · rw [hop_triple,ar.stop]
    · intro j pos lt u eq
      have phase : Fin.ofNat 3 j = 0 :=
        (hop_phase C T (m i) j).symm.trans (congrArg Prod.snd eq)
      have mod : j % 3 = 0 := congrArg Fin.val phase
      obtain ⟨k,hk⟩ : ∃ k, j = 3*k := ⟨j/3,by omega⟩
      subst j
      rw [hop_triple] at eq
      exact ar.inside i k (by omega) (by omega) u (congrArg Prod.fst eq)
  · intro w
    refine ⟨fun i => ?_,fun i => ?_,?_⟩
    · have := (w i).1
      omega
    · have h := (w i).2.1
      rw [hop_triple] at h
      exact congrArg Prod.fst h
    · intro i j pos lt u eq
      apply (w i).2.2 (3*j) (by omega) (by omega) u
      rw [hop_triple,eq]

/-- Concatenation is allowed only if the intermediate endpoint does
not already count as a phase-zero arrival. -/
theorem Way.append {m : I → A} {f : A × Fin 3 → A × Fin 3}
    {x y z : A × Fin 3} {j k : Nat}
    (h : Way f m x y j) (g : Way f m y z k) (mid : y.2 ≠ 0) :
    Way f m x z (j+k) := by
  refine ⟨Nat.add_pos_left h.1 _,?_,?_⟩
  · rw [iter_add,h.2.1,g.2.1]
  · intro l pos lt u eq
    by_cases small : l < j
    · exact h.2.2 _ pos small u eq
    by_cases same : l = j
    · rw [same,h.2.1] at eq
      exact mid (congrArg Prod.snd eq)
    obtain ⟨r,rfl⟩ : ∃ r, l = j+r := ⟨l-j,by omega⟩
    rw [iter_add,h.2.1] at eq
    exact g.2.2 _ (by omega) (by omega) u eq

theorem Way.unique {m : I → A} {f : A × Fin 3 → A × Fin 3}
    {x : A × Fin 3} {j k : Nat} {i u : I}
    (h : Way f m x (m i,0) j) (g : Way f m x (m u,0) k) : j = k := by
  have a : ¬ j < k := fun lt => g.2.2 _ h.1 lt i h.2.1
  have b : ¬ k < j := fun lt => h.2.2 _ g.1 lt u g.2.1
  omega

theorem rowOK_way {T C : Lift.Perm A} {m : I → A} {s : I → I} {d : Vec}
    (tar : Target C.f m) (ar : Arcs T.f m s d) (i : I) (b : Fin 3)
    (last : I) (w : List Nat) (ok : rowOK s d last (afterJump i b) b w = true) :
    Way (hop C.f T.f) m (m i,b) (m last,0) (cost d w) := by
  induction w generalizing i b with
  | nil => contradiction
  | cons j w ih =>
    simp only [rowOK,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨hj,ok⟩ := ok
    subst j
    simp only [cost,List.map_cons,List.sum_cons,Fin.ofNat_val_eq_self]
    have first := hop_arc tar ar i b
    split at ok
    · rename_i phase
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨endAt,empty⟩ := ok
      cases w with
      | nil =>
        rw [endAt,phase] at first
        exact first
      | cons => contradiction
    · rename_i phase
      exact first.append (ih _ _ ok) phase

/-- For any pattern with the stated return words, matching all the
weighted row sums is equivalent to the prescribed physical first returns. -/
theorem rows_arcs {T C : Lift.Perm A} {m : I → A} {p : Pat} {q e : Vec}
    (tar : Target C.f m) (ar : Arcs T.f m p.ret (p.seg q))
    (rows : Rows p q) (pos : ∀ i, 0 < e i) :
    Arcs (phys C.f T.f) m nextM e ↔ Fits p q e := by
  have given (i : I) := rowOK_way tar ar i 0 (nextM i) (p.rows[i.val]?.getD []) (rows i)
  rw [hop_phys]
  constructor
  · intro ways i
    exact (given i).unique (ways i)
  · intro fits i
    refine ⟨Nat.mul_pos (by decide) (pos i),?_⟩
    rw [← fits i]
    exact (given i).2

theorem Way.same_end {m : I → A} {f : A × Fin 3 → A × Fin 3}
    {x : A × Fin 3} {j k : Nat} {i u : I}
    (h : Way f m x (m i,0) j) (g : Way f m x (m u,0) k)
    (inj : Function.Injective m) : i = u := by
  have eq := h.unique g
  subst k
  exact inj (congrArg Prod.fst (h.2.1.symm.trans g.2.1))

private theorem firstZero {f : A × Fin 3 → A × Fin 3} {m : I → A}
    {x : A × Fin 3} {j : Nat} {i : I} (pos : 0 < j) (eq : iter f j x = (m i,0)) :
    ∃ k u, Way f m x (m u,0) k := by
  induction j using Nat.strongRecOn generalizing i with
  | ind j ih =>
    by_cases earlier : ∃ k, 0 < k ∧ k < j ∧ ∃ u, iter f k x = (m u,0)
    · obtain ⟨k,hk,lt,u,he⟩ := earlier
      exact ih k lt hk he
    exact ⟨j,i,pos,eq,fun k hk lt u he => earlier ⟨k,hk,lt,u,he⟩⟩

private theorem nextZero {C T : A → A} {m : I → A} {e : Vec}
    (ar : Arcs (phys C T) m nextM e) (cov : Covered (phys C T) m)
    (i : I) (b : Fin 3) : ∃ k u, Way (hop C T) m (m i,b) (m u,0) k := by
  have atZero : ∃ n y, iter (hop C T) n (m i,b) = (y,0) := by
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) b with rfl | rfl | rfl
    · exact ⟨0,m i,rfl⟩
    · refine ⟨2,T (C (T (m i))),?_⟩
      simp only [iter,hop]
      rfl
    · refine ⟨1,T (C (m i)),?_⟩
      simp only [iter,hop]
      rfl
  obtain ⟨n,y,eq⟩ := atZero
  obtain ⟨a,j,lt,rfl⟩ := ar.locate cov y
  apply firstZero (j := n + 3*(e a - j)) (i := nextM a) (by omega)
  rw [iter_add,eq,hop_triple,← iter_add,Nat.add_sub_of_le (Nat.le_of_lt lt),ar.stop]

/-- Each departure carries the label of the next phase-zero marker
and the number of steps to it. This strictly decreases before the
end of the row and rules out any internal cycle. -/
theorem distances {T C : Lift.Perm A} {m : I → A} {s : I → I} {d e : Vec}
    (tar : Target C.f m) (ar : Arcs T.f m s d)
    (ax : Arcs (phys C.f T.f) m nextM e) (cov : Covered (phys C.f T.f) m) :
    ∃ dest : I → Fin 3 → I, ∃ len : I → Fin 3 → Nat,
      (∀ i, dest i 0 = nextM i) ∧ (∀ i b, 0 < len i b) ∧ ∀ i b,
      let a := afterJump i b
      let j := s a
      let c := b + Fin.ofNat 3 (d a)
      if c = 0 then dest i b = j ∧ len i b = d a
      else dest i b = dest j c ∧ len i b = d a + len j c := by
  let len (i b) := Classical.choose (nextZero ax cov i b)
  let dest (i b) := Classical.choose (Classical.choose_spec (nextZero ax cov i b))
  have ok (i b) : Way (hop C.f T.f) m (m i,b) (m (dest i b),0) (len i b) :=
    Classical.choose_spec (Classical.choose_spec (nextZero ax cov i b))
  refine ⟨dest,len,fun i => (ok i 0).same_end ((hop_phys _ _ _ _).mp ax i) tar.inj,
    fun i b => (ok i b).1,?_⟩
  intro i b
  have one := hop_arc tar ar i b
  dsimp only
  split
  · rename_i phase
    rw [phase] at one
    exact ⟨(ok i b).same_end one tar.inj,(ok i b).unique one⟩
  · rename_i phase
    have both := one.append (ok _ _) phase
    exact ⟨(ok i b).same_end both tar.inj,(ok i b).unique both⟩

#print axioms distances
#print axioms hop_arc
#print axioms hop_phys
#print axioms rows_arcs

end Bilinear
