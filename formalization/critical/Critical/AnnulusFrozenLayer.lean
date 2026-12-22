import Critical.MeterRecursion
import Critical.AnnulusFrozenRoom
import Critical.AnnulusFrozenPure

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFrozenLayerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 170000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

namespace Gauge.Room
variable (h : s.Room w)
open RealAxis.HeatSymbol

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

/-- The measured physical operator on the restored sample. -/
def frozenLayer (j : ℕ) (z : ℕ → Ω) := (h.frozenStage j).A (restore W z)
def frozenMask (j : ℕ) (z : ℕ → Ω) :=
  m.amplitude W s.grid (decisionMatrix) ⌊A⌋₊ j (h.frozenStage j) (restore W z)

theorem frozen_bounded (hj : j ≤ s.grid.k) (z : Space Ω) :
    ‖(h.frozenStage j).V z‖ ≤ q.setup.potential/s.startTime := by
  let hn := s.rolling_good.2.1.1
  let f := (m.rule W s.grid (decisionMatrix) ⌊A⌋₊).flow s.grid hn h.source
  let r := f.run h.source z h.standard (h.clipped z) s.rolling_good
    (Frozen.physical W m s.grid h.cube hn h.frozen_range h.source s.width rfl
      (seed_commutes φ (Seed.copy W 0) B h.data.i h.data.c _) z)
  exact Alarm.amplitude r j hj

theorem frozen_gap (hj : j < s.grid.k) (z : ℕ → Ω) :
    Screen.Lower h.symbol (Screen.form (h.frozenLayer j z)) (s.grid.t (j+1)) (δ₀) :=
  h.frozen_lower hj.le (restore W z) _ (s.grid.step j hj).1 (s.grid.drift j hj).2

theorem frozen_above : Frozen.Above h.symbol (decisionMatrix) := by
  have hc := Frozen.close_matrix h.cube (hd₀) h.frozen_range
  rw [← Frozen.pinned (hd₀) q.setup.small hc]
  exact Frozen.above _ _ _

theorem frozen_step (j : ℕ) (z : ℕ → Ω) :
    (h.frozenStage (j+1)).V (restore W z) = (h.frozenStage j).V (restore W z) + s.update j (h.frozenMask j z) := by
  let f := m.rule W s.grid (decisionMatrix) ⌊A⌋₊
  let hn := s.rolling_good.2.1.1
  change ((f.flow s.grid hn h.source).layer h.source (j+1)).start.V (restore W z) = _
  let b := ((f.flow s.grid hn h.source).layer h.source j).start
  let T := Screen.CutHeat.operator (div_pos (s.grid.pos (j+1)) (sq_pos_of_pos hn))
    (Seed.χ_measurable (s.grid.t (j+1))) (Seed.χ_range (s.grid.t (j+1)))
  change _ = b.V (restore W z) + Screen.correction q.setup.M (s.grid.t (j+1)) T
    (Screen.multiplication (f.m j b (restore W z)))
  rw [← f.change s.grid hn h.source j (restore W z)]
  rfl

end Gauge.Room
end Critical.Shield.Method.Vary
