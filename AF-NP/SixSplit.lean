import SixCheck

/-! A split proof of the finite traversal. The initial check must hand off
every surviving state to a checked subtree. The index is untrusted. -/
namespace Six.Check.Split

abbrev Test := List Nat → List Nat → Nat → Nat → Bool

def initial (k : Test) : Nat → Test
  | 0 => k
  | n+1 => fun src dst m w =>
    choices m src dst fun i j t =>
      glue m i j t fun m =>
        initial k n (src.erase i) (dst.erase j) m (put w i (3*j+t))

private theorem join_mono {f g : Nat → Bool} (m u v : Nat)
    (imp : ∀ a, f a = true → g a = true) (h : join m u v f = true) :
    join m u v g = true := by
  unfold join at *
  dsimp only at *
  split
  · rfl
  · next ha => exact imp _ (by rwa [ite_eq_right ha] at h)

private theorem each_mono {f g : Nat → Bool} (l : List Nat) (a i : Nat)
    (imp : ∀ x, f x = true → g x = true) (h : each l a i f = true) :
    each l a i g = true := by
  unfold each at *
  split
  · next ha =>
      rw [ite_eq_left ha, Bool.or_eq_true] at h
      rw [Bool.or_eq_true]
      exact h.imp_right (imp i)
  · next ha =>
      rw [ite_eq_right ha] at h
      exact List.all_eq_true.mpr (fun x hx => imp x (List.all_eq_true.mp h x hx))

private theorem choices_mono {f g : Nat → Nat → Nat → Bool}
    (m : Nat) (src dst : List Nat)
    (imp : ∀ a b t, f a b t = true → g a b t = true)
    (h : choices m src dst f = true) :
    choices m src dst g = true := by
  unfold choices at *
  dsimp only at *
  split
  · next ha =>
      rw [ite_eq_left ha] at h
      exact List.all_eq_true.mpr fun t ht =>
        each_mono _ _ _ (fun a => imp a _ t) (List.all_eq_true.mp h t ht)
  · next ha =>
      rw [ite_eq_right ha] at h
      exact List.all_eq_true.mpr fun t ht =>
        each_mono _ _ _ (fun b => imp _ b t) (List.all_eq_true.mp h t ht)

theorem splice {k : Test} (r : Nat)
    (imp : ∀ a b m w, k a b m w = true → walk r a b m w = true)
    (n : Nat) (src dst : List Nat) (m w : Nat)
    (h : initial k n src dst m w = true) :
    walk (r+n) src dst m w = true := by
  induction n generalizing src dst m w with
  | zero => exact imp _ _ _ _ h
  | succ n ih =>
    simp only [initial] at h
    rw [Nat.add_succ,walk]
    refine choices_mono _ _ _ ?_ h
    intro i j t hg
    unfold glue at hg ⊢
    refine join_mono _ _ _ ?_ hg
    intro u hu
    refine join_mono _ _ _ ?_ hu
    intro v hv
    refine join_mono _ _ _ ?_ hv
    intro p hp
    exact ih _ _ _ _ hp

inductive Tree where
  | leaf (src dst : List Nat) (m w : Nat)
  | fork (pivot : Nat) (l r : Tree)

def matchState : Tree → Test
  | .leaf s d m w => fun a b u v => w == v && m == u && s == a && d == b
  | .fork x l r => fun a b m w =>
    if w < x then matchState l a b m w else matchState r a b m w

def Valid (n : Nat) : Tree → Prop
  | .leaf a b m w => walk n a b m w = true
  | .fork _ l r => Valid n l ∧ Valid n r

theorem merge {n : Nat} {l r : Tree} (x : Nat) (hl : Valid n l) (hr : Valid n r) :
    Valid n (.fork x l r) := by
  rw [Valid]
  exact ⟨hl,hr⟩

theorem leaf {n : Nat} {a b : List Nat} {m w : Nat} (h : walk n a b m w = true) :
    Valid n (.leaf a b m w) := by
  rw [Valid]
  exact h

theorem Valid.accepted {n : Nat} {t : Tree} (ht : Valid n t)
    (a b : List Nat) (m w : Nat) (h : matchState t a b m w = true) :
    walk n a b m w = true := by
  induction t with
  | leaf s d u v =>
    simp only [matchState,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
    exact ht
  | fork x l r hl hr =>
    rw [Valid] at ht
    simp only [matchState] at h
    split at h
    · exact hl ht.1 h
    · exact hr ht.2 h

theorem certified (n r : Nat) (size : r+n = 12) (t : Tree) (cover : Valid r t)
    (front : initial (matchState t) n (List.range 12) (List.range 12) start 0 = true) :
    verified = true := by
  have full := splice r cover.accepted n _ _ _ _ front
  rw [size] at full
  exact full

#print axioms certified

end Six.Check.Split
