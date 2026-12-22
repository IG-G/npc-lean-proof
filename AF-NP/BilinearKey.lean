import BilinearCheck
import BilinearWords

/-! Recover permutation entries and positive arc lengths from the
five-bit slots used in the enumeration of the adjacent pairing. -/
namespace Bilinear.Check

private def readsBack (p : Pat) : Bool :=
  decide (∀ i : I, get (key p) i.val = 3*(p.ret i).val+(p.r[i.val]?.getD 0)%3)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem roundtrip : table.all readsBack = true := by decide +kernel

private theorem residue {s : I → I} {d : Vec} {w : Nat}
    (eq : ∀ i : I, get w i.val = 3*(s i).val+(d i)%3) (l : List I) :
    ((l.map Fin.val).map (fun i => get w i)).sum % 3 = (l.map d).sum % 3 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,eq]
    omega

theorem unpack {s : I → I} {d : Vec} {w : Nat} (hd : ∀ i, 0 < d i)
    (sum : (List.ofFn d).sum % 3 = 0)
    (eq : ∀ i : I, get w i.val = 3*(s i).val+(d i)%3)
    (test : ok w = true) : ∃ p ∈ table, ∃ q, s = p.ret ∧ d = p.seg q := by
  have sm := residue eq (List.ofFn id)
  rw [show (List.ofFn (id : I → I)).map Fin.val = List.range 8 from rfl,
      List.map_ofFn,Function.comp_id,sum] at sm
  simp only [ok,sm,bne_self_eq_false,Bool.false_or,List.any_eq_true,
    beq_iff_eq] at test
  obtain ⟨p,hp,rfl⟩ := test
  have back := List.all_eq_true.mp roundtrip p hp
  simp only [readsBack,decide_eq_true_eq] at back
  refine ⟨p,hp,fun i => (d i - 1)/3,?_,?_⟩
  · funext i
    apply Fin.ext
    have e := (eq i).symm.trans (back i)
    omega
  · funext i
    have e := (eq i).symm.trans (back i)
    have h := pat_codes hp i
    have pos := hd i
    dsimp only [Pat.seg]
    omega

#print axioms unpack
end Bilinear.Check
