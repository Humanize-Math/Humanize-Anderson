import Critical.ModulationBefore
import Critical.ModulationSum

/-! Exact telescoping of the physical operator. The mask in
each summand is evaluated at the correct restored sample. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance modTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modTapeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


open Alarm.Mass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Outer TwoLoop.Return
variable (u : SectionAt r)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

def layerAt (t : ℝ) (j : ℕ) (z : ℕ → Ω) : Op :=
  (t:ℂ) • m.increase W φ p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 j z

theorem mod_split (z : ℕ → Ω) :
    let y := m.physicalContact W φ q p r h u ht hp hd
    let V := Seed.copy W 0
    (y.S:ℂ) • (y.bare z-freeNoise φ V p.i p.g z+massDrift p.c) =
      Density.clipOperator φ V p.i B y.S z -
        ∑ j ∈ Finset.range u.k, m.layerAt W φ q p r h y.S j z := by
  intro y V
  let T (j : ℕ) := (m.reached W φ q p r h j).start.V z
  have he (j) : m.layerAt W φ q p r h y.S j z = (y.S:ℂ) • T (j+1) - (y.S:ℂ) • T j := by
    rw [← smul_sub];rfl
  have hi : T 0 = -initialEffectivePotential B p.i.strength p.i.ε (p.c-1)
      (φ.sample V p.i.ε z) := m.initial_potential W φ q p r h z
  simp_rw [he]
  rw [Finset.sum_range_sub (fun j => (y.S:ℂ) • T j),hi,← Density.clip_subtract]
  change (y.S:ℂ) • (-T u.k-freeNoise φ V p.i (coupling p.i.strength p.i.ε) z+massDrift p.c) = _
  simp only [smul_add,smul_sub,smul_neg]
  abel

include ht hp in
theorem layer_shifts {j : ℕ} (hj : j < u.k)
    (k : Grid 4) (hk : squareSum (periodicFrequency 1 k) ≤ 128)
    (he : ∀ l, (supply P).real (m.active W φ p.i r B p.c p.kinetic
      (Readout.reference p) h.good.2.1.1 j l) ≤ Real.exp (-β*N)) :
    let t := RealAxis.HeatSymbol.time u.s
    SparseShifts (Seed.product P) (shift k) (m.layerAt W φ q p r h t j)
      (Real.sqrt t) (8000000*Real.sqrt (layerCost (B := B) q p t)) := by
  intro t
  have hj' := hj.trans_le u.stop
  have hb (z) : ‖m.increase W φ p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 j z‖ ≤
      2*(q.setup.potential/micro (L+1) B p.i) := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (m.reached_uniform W φ q p r h ht hp hj' z)
      (m.reached_uniform W φ q p r h ht hp hj'.le z))
  exact m.increase_modulated W φ p.i r B p.c p.kinetic (Readout.reference p)
    h.good.2.1.1 j hj' (Real.exp_pos _).le (RealAxis.HeatSymbol.time_pos _)
    ((r.increasing hj u.stop).trans u.before) k hk he hb

end Critical.Shield.Method
