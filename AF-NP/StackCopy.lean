import StackTools
import Prefix

namespace TreeTime.Stack

/-- All auxiliary registers are clear before and after the call. -/
def Built (p : Prog) : Prop :=
  ∃ (c : Cmd) (b : Poly), c.Det ∧ ∀ x : D,
    Run c (x.bits ::: empty) ((p.eval x).bits ::: empty) (b.val x.size)

def join : Cmd := move ;; up ;; .push 0 true
theorem join_det : join.Det := ⟨move_det,up_det,trivial⟩

theorem join_run (a b : D) : Run join (a.bits ::: b.bits ::: empty)
    ((D.pair a b).bits ::: empty) (16*(a.size+b.size)+5) := by
  have p := move_run a.bits b.bits empty
  have q := up_run [] (a.bits ++ b.bits) empty
  have r := Run.push 0 true ((a.bits ++ b.bits) ::: empty)
  simp at p q r
  exact (p.seq (q.seq r)).mono (by omega)

private def copyStep (i k l : Nat) : Cmd :=
  .cond i (some true) (.push k true ;; .push l true) (.push k false ;; .push l false) ;;
  .pop i

def clone (i j k l : Nat) := .loop i none (copyStep i k l) ;; transfer k i ;; transfer l j

theorem clone_det (i j k l : Nat) : (clone i j k l).Det := by
  simp [clone,copyStep,Cmd.Det,transfer_det]

private theorem copyStep_run (i k l : Nat) (s : Store)
    (ik : i ≠ k) (il : i ≠ l) (kl : k ≠ l)
    (b : Bool) (x : Bits) (h : s i = b :: x) :
    Run (copyStep i k l) s
      (put (put (put s k (b :: s k)) l (b :: s l)) i x) 4 := by
  have pushes := (Run.push k b s).seq (Run.push l b (put s k (b :: s k)))
  rw [show put s k (b :: s k) l = s l by simp [put,Ne.symm kl]] at pushes
  have p := Run.pop i (put (put s k (b :: s k)) l (b :: s l))
  rw [show (put (put s k (b :: s k)) l (b :: s l) i).tail = x by simp [put,ik,il,h]] at p
  cases b
  · exact .seq (.no (by simp [h]) pushes) p
  · exact .seq (.yes (by simp [h]) pushes) p

private theorem copyLoop_run (i k l : Nat) (ik : i ≠ k) (il : i ≠ l) (kl : k ≠ l)
    (x : Bits) (s : Store) (h : s i = x) :
    Run (.loop i none (copyStep i k l)) s
      (put (put (put s i []) k (x.reverse ++ s k)) l (x.reverse ++ s l)) (5*x.length+1) := by
  induction x generalizing s with
  | nil =>
    have e : put (put (put s i []) k ([].reverse ++ s k)) l ([].reverse ++ s l) = s := by
      funext a
      simp only [put,List.reverse_nil,List.nil_append]
      grind
    rw [e]
    exact .done (by simp [h])
  | cons b x ih =>
    let t := put (put (put s k (b :: s k)) l (b :: s l)) i x
    have r := ih t (by simp [t,put])
    have e : put (put (put t i []) k (x.reverse ++ t k)) l (x.reverse ++ t l) =
        put (put (put s i []) k ((b :: x).reverse ++ s k)) l ((b :: x).reverse ++ s l) := by
      funext a
      simp [put,t,Ne.symm ik,Ne.symm il,kl]
      grind
    rw [e] at r
    exact (Run.more (by simp [h]) (copyStep_run i k l s ik il kl b x h) r).mono (by simp; omega)

theorem clone_run (i j k l : Nat) (s : Store) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (ej : s j = []) (ek : s k = []) (el : s l = []) :
    Run (clone i j k l) s (put s j (s i)) (13*(s i).length+3) := by
  let a := put (put (put s i []) k (s i).reverse) l (s i).reverse
  let b := put (put a k []) i (s i)
  have f := copyLoop_run i k l ik il kl (s i) s rfl
  simp only [ek,el,List.append_nil] at f
  have h := transfer_run k i (Ne.symm ik) a
  rw [show a k = (s i).reverse by simp [a,put,kl],
    show a i = [] by simp [a,put,il,ik],List.reverse_reverse,List.append_nil,List.length_reverse] at h
  have g := transfer_run l j (Ne.symm jl) b
  rw [show b l = (s i).reverse by simp [a,b,put,Ne.symm il,Ne.symm kl],
    show b j = [] by simp [a,b,put,Ne.symm ij,jk,jl,ej],
    List.reverse_reverse,List.append_nil,List.length_reverse] at g
  have eq : put (put b l []) j (s i) = put s j (s i) := by
    funext z
    simp only [b,a,put]
    grind
  rw [eq] at g
  exact (f.seq (h.seq g)).mono (by omega)

theorem dup_run (a : Bits) : Run (clone 0 1 2 3) (a ::: empty) (a ::: a ::: empty)
    (13*a.length+3) := by
  have h := clone_run 0 1 2 3 (a ::: [] ::: empty) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  rw [cons_zero,put_succ,put_zero,cons_empty] at h
  exact h

end TreeTime.Stack
