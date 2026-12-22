import Critical.ReadoutPairs
import Critical.ReadoutLocal
import Critical.LocalExpansion
import Critical.SeedPrefix
import Critical.SeedNoise

/-! Section 16 for a family of actual finite-dimensional records.
Uniformity is required only for the comparison rate. The charts,
shooting plans and trace constants can change with the stopping radius. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

namespace Trajectory.Chart
variable (q : Chart)

structure Estimates (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u ρ β : ℝ) where
  screens : q.CellScreen φ W u ρ β
  comparison : q.TwoPaths φ W u
  short : q.ExpansionTests φ W u
  readout : q.LocalMeasurements φ W u

def Family : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ p : Chart, Nonempty (p.Estimates φ W u ρ β)

variable {q φ W u}

def Estimates.inputs {ρ β : ℝ} (h : q.Estimates φ W u ρ β) :
    Inputs (q.model φ W) φ W u where
  control := h.screens.continuation.path.control
  pairs := h.comparison.pairs.aligned
  tests := (h.screens.prefix h.comparison.single).some.stays
  cubic := h.short.localTests.heat.short.physical.screened
  damped := h.readout.measurements.recorded

theorem Family.uniform (h : Family φ W u) : Uniform φ W u Record.Box := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨p,⟨hs⟩⟩
  exact ⟨(hs.screens.prefix hs.comparison.single).some.regime⟩

theorem Family.base (h : Family φ W u) :
    ∃ p : Chart, Nonempty (Inputs (p.model φ W) φ W u) := by
  obtain ⟨ρ,hρ,hh⟩ := h
  obtain ⟨β,p,⟨hs⟩⟩ := hh.exists
  exact ⟨p,⟨hs.inputs⟩⟩

end Trajectory.Chart

variable {φ W u}
open Trajectory

theorem theorem_1_1_recorded (h : Chart.Family φ W u) : Theorem11 φ W u := by
  obtain ⟨p,⟨hs⟩⟩ := h.base
  exact theorem_1_1 hs h.uniform.orders

theorem critical_window_recorded (h : Chart.Family φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_recorded h).family

/-- One may carry out the local estimates on a product space.
The physical law, the window center and the limiting distributions
then transfer back to the original probability space. -/
theorem theorem_1_1_product (h : Chart.Family φ (Seed.copy W 0) u) : Theorem11 φ W u :=
  (theorem_1_1_recorded h).change_noise W

theorem critical_window_product (h : Chart.Family φ (Seed.copy W 0) u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_product h).family

end Critical
