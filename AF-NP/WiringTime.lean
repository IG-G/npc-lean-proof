import MatchTime
import PhaseTime
import PathTime
/-! One program chooses both full cycles from an incidence table. -/
namespace TreeTime
open GraphSlots Completion
variable {X : Type} {e : X → D}

def Graph.ends (a : Graph) : Space := ⟨_,a.port,a.ps⟩

private def close (a : Graph) (r : Rotation a.g) (wire : Port a.E → Port a.E)
    (short : Port a.E → Bool) (bw : Bijective wire) (fw : Full wire)
    (fa : Full (run (routes r) wire short)) : Wiring a.g := by
  let w := startH r.prev ∘ wire
  let l := siteCover a.l short
  have b : Bijective w := Bijective.comp (fromInverse (pathH_right r) (pathH_left r)) bw
  have eq : pathH r.next ∘ w = wire := funext fun _ => pathH_right r _
  obtain ⟨bh,bj⟩ := tables r b short
  exact ⟨r,w,short,b,fullH l.xs l.all bh.1 (eq.symm ▸ fw),
    projectAlt (fullAlt l.xs l.all bh.1 bj.1 fa)⟩

theorem wiring_time (a : X → Graph) (h : P e (fun x => (a x).code)) :
    ∃ w : ∀ x, Wiring (a x).g, P e (fun x => (a x).wiring (a x).port (w x)) := by
  obtain ⟨r,hr⟩ := rotation_time a h
  let s (x : X) := (a x).ends
  let path (x : X) := routes (r x)
  let p (x : X) := Port.spare (E := (a x).E) false
  let q (x : X) := Port.spare (E := (a x).E) true
  have bp (x) := routes_bijective (r x)
  have hs := port_time a h
  have hp := paths_time a r h hr
  have hp0 : P e (fun x => (s x).k (p x)) := P.const e (.pair (.num 2) (.bit false))
  have hq0 : P e (fun x => (s x).k (q x)) := P.const e (.pair (.num 2) (.bit true))
  obtain ⟨wire,take,hw,ht,good⟩ := align_time s path p q bp (fun _ bad => nomatch bad)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hs hp hp0 hq0
  obtain ⟨short,hsh,full⟩ := phase_time s path wire take bp (fun x => (good x).1)
    (fun x => (good x).2.2.1) (fun x => (good x).2.2.2) hs hp hw ht
  let w (x) := close (a x) (r x) (wire x) (short x) (good x).1 (good x).2.1 (full x)
  refine ⟨w,hr.pair (P.build s (fun x i => .pair ((a x).port ((w x).wire i))
    (.bit (short x i))) hs ?_)⟩
  intro Y k d i hd hi
  have iw := P.atFn (s ∘ k) (fun y => wire (k y)) i (hw.pull k hd) hi
  have ish := P.get (s ∘ k) (fun y j => D.bit (short (k y) j)) i (hsh.pull k hd) hi
  exact (start_time (a ∘ k) (fun y => r (k y)) (fun y => wire (k y) (i y))
    (h.pull k hd) (hr.pull k hd) iw).pair ish

#print axioms wiring_time
end TreeTime
