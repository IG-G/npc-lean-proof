import ProfileTimeCorePorts

/-! Uniform generation of the open core and its requested return map.
The list of marks may be empty and may contain repetitions. -/
namespace Count.Profile.Emit
open TreeTime Core
open GraphSlots (Rotation)
open Schedule (Ed netGraph)

private def graphOf {a : Net} {L : List a.V} (M : Marks a L) : Graph :=
  ⟨Ed M.T,GraphSAT.Vertex (formula a).V (formula a).Q ⊕ Fin M.T,
    (Key.fin _).prod Key.pos,(formula a).vertexKey.sum (Key.fin _),
    Schedule.listed M.T,netGraph M⟩

def input {a : Net} {L : List a.V} (M : Marks a L) (ρ : Rotation (netGraph M))
    (ha : Alternates ρ.next) : Routing.Input where
  sites := ⟨Site (Ed M.T),site (graphOf M),Schedule.sitesOf M⟩
  ports := ⟨Port (Ed M.T),port (graphOf M),Schedule.portsOf M⟩
  L := Part (Ed M.T)
  lk := partKey (graphOf M)
  c := core ρ.next
  ok := good ρ
  anchor := Schedule.anchor M
  port := .prod ((⟨0,M.pos⟩,.left),false) false .A
  π := (Schedule.wiring M.e).link.comp (normalize ρ ha)
  delay := Routing.budget (Schedule.wiring M.e) (normalize ρ ha) len

private def anchorCode : TreeTime.D :=
  let z := D.pair (.pair (.num 0) (Key.pos .left)) (.bit false)
  .pair (.pair (.num 2) (.pair z (Key.point .A)))
    (.pair (.num 0) (.pair (.pair z (.bit false)) (Key.point .A)))

variable {X : Type} {e : X → TreeTime.D}

private theorem assemble (d : X → Data) (hd : P e (fun x => (d x).code))
    (ρ : ∀ x, Rotation (d x).gr.g) (ha : ∀ x, Alternates (ρ x).next)
    (hr : P e (fun x => (d x).gr.rot (ρ x))) :
    P e (fun x => (input (d x).M (ρ x) (ha x)).code) := by
  have sites := rawSites (fun x => (d x).gr) ρ (Data.graph_time d hd) hr
  have slots := Data.ports_time d ρ ha hd hr
  exact (P.const e anchorCode).pair (sites.pair slots)

theorem core_time (a : X → Net) (L : ∀ x, List (a x).V)
    (ha : P e (fun x => (a x).code))
    (hL : P e (fun x => (a x).wkey.pack (L x))) :
    ∃ (M : ∀ x, Marks (a x) (L x)) (ρ : ∀ x, Rotation (netGraph (M x)))
      (alt : ∀ x, Alternates (ρ x).next),
      (∀ x, (M x).T = markCount (a x) (L x)) ∧
        P e (fun x => (input (M x) (ρ x) (alt x)).code) := by
  let d (x : X) : Data := ⟨a x,L x⟩
  have hd : P e (fun x => (d x).code) := ha.pair hL
  obtain ⟨ρ,alt,hr⟩ := Graph.alternating_time (fun x => (d x).gr) (Data.graph_time d hd)
  exact ⟨fun x => (d x).M,ρ,alt,fun x => (d x).count,assemble d hd ρ alt hr⟩

#print axioms core_time
end Count.Profile.Emit
