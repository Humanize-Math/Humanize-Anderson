import Critical.GridClosure
import PaperAlignment.SingleReadout
import FixedMass.Talenti

/-! Part II, §19. Run the fixed and moving grid proofs at each of the
prescribed parameters, not merely along some unspecified subsequence. -/
noncomputable section
namespace Critical.Single
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology Trajectory
open Trajectory.Chart Trajectory.FirstContact Shield Shield.Alarm.Selection
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1650000

def alpha : ℝ := 1/100000000

theorem admissible : ∀ᶠ j in atTop, Parameters alpha (b j) (beta j) ∧
    2*beta j ≤ 1/100000000 ∧ beta j ≤ (1/1000000000)/4000000 := by
  filter_upwards [b_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100000000000))] with j hj
  have hb : 0 < b j := by unfold b; positivity
  change b j < 1/100000000000 at hj
  unfold alpha beta
  refine ⟨⟨by norm_num,by norm_num,hb,?_,?_,?_,?_⟩,?_,?_⟩ <;> linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  [StandardBorelSpace Ω] [Nonempty Ω]

theorem tested : ∀ᶠ j in atTop,
    ∃ p : Parameters alpha (b j) (beta j), TestedEstimates φ W p := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [admissible] with j hj
  obtain ⟨hp,hβ,hsmall⟩ := hj
  have hfix := fixed_grid_complete φ W hp hT (1/1000000000)
  have hmov := moving_grid_complete φ W hp hT
  have hslots := (fixed_moving_grids hfix hmov).slots hT
    (by linarith : 8*beta j ≤ 1/1000) le_rfl (by norm_num) (by norm_num)
  exact ⟨hp,hslots.tested (half_windows hp hT) hT hβ (by linarith) (by norm_num)
    (by norm_num) le_rfl (by norm_num [alpha,Critical.Budget.tau,Critical.Budget.a])
    (by linarith)⟩

/-- Only the interpolation order changes at the readout step. -/
def plan {j : ℕ} (p : Parameters alpha (b j) (beta j)) : LocalPlan (alpha/2) where
  s := {p.schedule with n := 25001}
  upper := p.readout.upper
  stopping := p.readout.stopping
  damping := p.readout.damping
  order := by
    change 8*beta j < ((↑(25001:ℕ):ℝ)-1)*(beta j/2000)
    push_cast
    linarith only [p.positive]
  loss := p.readout.loss
  δ := p.readout.δ
  gap := p.readout.gap
  C := p.readout.C
  large := p.readout.large
  power := p.readout.power

end Critical.Single
