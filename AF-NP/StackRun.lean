import StackLang

namespace TreeTime.Stack

@[simp] theorem cons_zero (x : Bits) (s : Store) : (x ::: s) 0 = x := rfl
@[simp] theorem cons_succ (x : Bits) (s : Store) (i : Nat) : (x ::: s) (i+1) = s i := rfl

@[simp] theorem put_zero (x : Bits) (s : Store) (a : Bits) :
    put (x ::: s) 0 a = a ::: s := by
  funext i; cases i <;> simp [put]

@[simp] theorem put_succ (x : Bits) (s : Store) (i : Nat) (a : Bits) :
    put (x ::: s) (i+1) a = x ::: put s i a := by
  funext j; cases j <;> simp [put]

def Cmd.shift : Cmd → Cmd
  | .skip => .skip
  | .push i b => .push (i+1) b
  | .pop i => .pop (i+1)
  | .seq a b => .seq a.shift b.shift
  | .cond i o a b => .cond (i+1) o a.shift b.shift
  | .loop i o a => .loop (i+1) o a.shift
  | .choice a b => .choice a.shift b.shift

variable {c d : Cmd} {s u t : Store} {n m i : Nat} {o : Option Bool}

theorem Cmd.Det.shift (h : c.Det) : c.shift.Det := by
  induction c <;> simp_all [Cmd.Det,Cmd.shift]

theorem Exec.shift (a : Bits) (h : Exec c s t n) : Exec c.shift (a ::: s) (a ::: t) n := by
  induction h with
  | skip s => exact .skip _
  | push i b s => simpa [Cmd.shift] using Exec.push (i+1) b (a ::: s)
  | pop i s => simpa [Cmd.shift] using Exec.pop (i+1) (a ::: s)
  | seq _ _ h g => exact .seq h g
  | yes e _ h => exact .yes e h
  | no e _ h => exact .no e h
  | done e => exact .done e
  | more e _ _ h g => exact .more e h g
  | left _ h => exact .left h
  | right _ h => exact .right h

namespace Run

theorem mono (h : Run c s t n) (le : n ≤ m) : Run c s t m := by
  obtain ⟨k,h,l⟩ := h
  exact ⟨k,h,Nat.le_trans l le⟩

theorem skip (s) : Run .skip s s 1 := ⟨_,.skip _,Nat.le_refl _⟩
theorem push (i b s) : Run (.push i b) s (put s i (b :: s i)) 1 :=
  ⟨_,.push i b s,Nat.le_refl _⟩
theorem pop (i s) : Run (.pop i) s (put s i (s i).tail) 1 :=
  ⟨_,.pop i s,Nat.le_refl _⟩

theorem seq (h : Run c s u n) (g : Run d u t m) : Run (.seq c d) s t (n+m) := by
  obtain ⟨_,h,l⟩ := h
  obtain ⟨_,g,k⟩ := g
  exact ⟨_,.seq h g,Nat.add_le_add l k⟩

theorem yes (e : (s i).head? = o) (h : Run c s t n) : Run (.cond i o c d) s t (n+1) := by
  obtain ⟨_,h,l⟩ := h
  exact ⟨_,.yes e h,Nat.succ_le_succ l⟩

theorem no (e : (s i).head? ≠ o) (h : Run d s t n) : Run (.cond i o c d) s t (n+1) := by
  obtain ⟨_,h,l⟩ := h
  exact ⟨_,.no e h,Nat.succ_le_succ l⟩

theorem done (e : (s i).head? = o) : Run (.loop i o c) s s 1 := ⟨_,.done e,Nat.le_refl _⟩

theorem more (e : (s i).head? ≠ o) (h : Run c s u m) (g : Run (.loop i o c) u t n) :
    Run (.loop i o c) s t (m+n+1) := by
  obtain ⟨_,h,l⟩ := h
  obtain ⟨_,g,k⟩ := g
  exact ⟨_,.more e h g,Nat.succ_le_succ (Nat.add_le_add l k)⟩

theorem left (h : Run c s t n) : Run (.choice c d) s t (n+1) := by
  obtain ⟨_,h,l⟩ := h
  exact ⟨_,.left h,Nat.succ_le_succ l⟩

theorem right (h : Run d s t n) : Run (.choice c d) s t (n+1) := by
  obtain ⟨_,h,l⟩ := h
  exact ⟨_,.right h,Nat.succ_le_succ l⟩

theorem shift (a : Bits) (h : Run c s t n) : Run c.shift (a ::: s) (a ::: t) n := by
  obtain ⟨_,h,l⟩ := h
  exact ⟨_,h.shift a,l⟩

end Run
end TreeTime.Stack
