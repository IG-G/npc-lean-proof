import NPTime
import CoverTime

/-! Ordinary uniform straight-line verifiers are included in the network model.
The circuit generator sees only the input length, in unary. It prints the
certificate length, a row per gate with argument names, and the output name.
The actual input bits are inserted separately by the grounding program. -/
namespace TreeTime
open CircuitSAT

def word (w : List Bool) := D.list (w.map D.bit)

namespace CircuitTime
variable {n b g : Nat}

def wireKey (n b g : Nat) : Key (Wire (Fin n) (Fin b) g) :=
  (Key.fin n).sum ((Key.fin b).sum (Key.fin g))

def args (c : Circuit (Fin n) (Fin b) g) (i : Fin g) :=
  D.pair (wireKey n b g (c.arg i false)) (wireKey n b g (c.arg i true))

def code (c : Circuit (Fin n) (Fin b) g) :=
  D.pair (.num b) (.pair ((Key.fin g).tab (Lift.Cover.fin g).xs (args c))
    (wireKey n b g c.out))

def ground (c : Circuit (Fin n) (Fin b) g) (input : Fin n → Bool) : Net where
  V := Wire (Fin n) (Fin b) g
  G := Row (Fin n) g
  wires := Circuit.wires (Lift.Cover.fin n) (Lift.Cover.fin b) g
  gates := Circuit.rows (Lift.Cover.fin n) g
  wkey := wireKey n b g
  gkey := (Key.fin n).sum ((Key.fin g).sum Key.unit)
  network := c.network input

theorem wordLength : P word (fun w => D.num w.length) :=
  (P.length (xs := fun w => w.map D.bit) (P.arg word)).cast (fun w => by simp)

theorem readBit {Y : Type} (r : Y → List Bool) (u : Y → D) (i : ∀ y, Fin (r y).length)
    (hu : P u (fun y => word (r y))) (hi : P u (fun y => D.num (i y).val)) :
    P u (fun y => D.bit ((r y).get (i y))) := by
  refine (P.read (xs := fun y => (r y).map D.bit) (i := fun y => (i y).val)
    hu hi (fun y => by simp)).cast ?_
  intro y
  rw [List.getElem_map]
  rfl

theorem emit {bits gates : Nat → Nat}
    (c : ∀ n : Nat, Circuit (Fin n) (Fin (bits n)) (gates n))
    (h : P D.num (fun n => code (c n))) :
    P word (fun w => (ground (c w.length) w.get).code) := by
  have hc := h.pull List.length wordLength
  let k (w : List Bool) := Key.fin w.length
  let l (w : List Bool) := Key.fin (bits w.length)
  let m (w : List Bool) := Key.fin (gates w.length)
  let inputs (w : List Bool) := Lift.Cover.fin w.length
  let free (w : List Bool) := Lift.Cover.fin (bits w.length)
  let rows (w : List Bool) := Lift.Cover.fin (gates w.length)
  let data (w : List Bool) := args (c w.length)
  have old := P.keys m rows data hc.snd.fst
  apply P.pair
  · have combined := P.combine l m free rows (P.range (n := fun w : List Bool => bits w.length) hc.fst) old
    exact P.combine k (fun w => (l w).sum (m w)) inputs
      (fun w => GraphSAT.combine (free w) (rows w)) wordLength.range combined
  · let row (w : List Bool) (i : Row (Fin w.length) (gates w.length)) :=
      let a := ground (c w.length) w.get
      D.pair (a.gkey i) (a.row i)
    apply P.blocks inputs (fun w => GraphSAT.combine (rows w) Circuit.outputRow) row
    · apply P.map (fun w => (inputs w).xs) (fun w => (k w).code) _ wordLength.range
      intro Y r u i hu hi
      let x := hi.tagged false
      exact x.pair ((x.pair (readBit r u i hu hi)).tagged false)
    · apply P.blocks rows (fun _ => Circuit.outputRow) (fun x i => row x (.inr i))
      · apply P.map (fun w => (rows w).xs) (fun w i => .pair (m w i) (data w i)) _ hc.snd.fst
        intro Y r u i _ hi
        exact ((hi.fst.tagged false).tagged true).pair
          (hi.snd.fst.nand hi.snd.snd ((hi.fst.tagged true).tagged true))
      · let key := ((P.const word .nil).tagged true).tagged true
        let pin := (hc.snd.snd.pair (P.const word (.bit true))).tagged false
        exact (key.pair pin).pair (P.const word .nil)

#print axioms emit
end CircuitTime

theorem NP_of_uniform_circuit {bits gates : Nat → Nat}
    (c : ∀ n : Nat, Circuit (Fin n) (Fin (bits n)) (gates n))
    (uniform : P D.num (fun n => CircuitTime.code (c n)))
    (L : List Bool → Prop)
    (accepts : ∀ w, L w ↔ ∃ z, (c w.length).eval w.get z = true) :
    NP word L :=
  ⟨fun w => CircuitTime.ground (c w.length) w.get, CircuitTime.emit c uniform,
    fun w => (accepts w).trans ((c w.length).correct w.get)⟩

#print axioms NP_of_uniform_circuit
end TreeTime
