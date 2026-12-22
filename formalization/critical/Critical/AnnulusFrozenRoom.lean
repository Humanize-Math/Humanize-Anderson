import Critical.MeterBasis
import Critical.AnnulusFrozenFlow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFrozenRoomInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Only the decision operator has a fixed reference.
The principal symbol of the source and all readings remains physical. -/
def frozenStage (j : ℕ) :=
  (((m.rule W s.grid (decisionMatrix) ⌊A⌋₊).flow s.grid s.rolling_good.2.1.1 h.source).layer h.source j).start

theorem frozen_range : matrixCube h.data.G ((δ₀)/256) := by
  rw [data,(values h.pos w.2.1 h.inside).2.2]
  exact Trajectory.Body.cube _ (h.principal.trans (div_le_div_of_nonneg_right s.step (by norm_num)))

theorem frozen_identical (hj : j ≤ s.grid.k) :
    let a := Readout.reference h.data
    let f := Frozen.rule W m s.grid a ⌊A⌋₊
    (((f.flow s.grid s.rolling_good.2.1.1 h.source).layer h.source j).start) = h.frozenStage j :=
  Frozen.fixed_flow W m s.grid h.cube s.rolling_good.2.1.1 h.source s.width s.rolling_good rfl
    h.standard (seed_commutes φ (Seed.copy W 0) B h.data.i h.data.c _)
    h.clipped h.frozen_range j hj

theorem frozen_lower (hj : j ≤ s.grid.k) (z : Space Ω) (t : ℝ)
    (ht : s.grid.t j ≤ t) (ht' : t ≤ (1+10*q.setup.δ/2)*s.grid.t j) :
    Screen.Lower (Readout.reference h.data) (Screen.form ((h.frozenStage j).A z))
      t (10*q.setup.δ) := by
  rw [← h.frozen_identical hj]
  exact Frozen.gap W m s.grid h.cube s.rolling_good.2.1.1 h.source s.width s.rolling_good rfl
    h.standard (seed_commutes φ (Seed.copy W 0) B h.data.i h.data.c _) z (h.clipped z)
    j hj t ht ht'

theorem frozen_sensor (hj : j < s.grid.k) (z : Space Ω) :
    Screen.Lower (decisionMatrix) (Screen.form ((h.frozenStage j).A z))
      (s.grid.t (j+1)) (δ₀) := by
  have hc := Frozen.close_matrix h.cube (hd₀) h.frozen_range
  rw [←Frozen.pinned (hd₀) q.setup.small hc]
  exact (Frozen.above (hd₀) q.setup.small _).lower (s.grid.pos _) (h.frozen_lower hj.le z _
    (s.grid.step j hj).1 (s.grid.drift j hj).2)

theorem frozen_cost {t : ℝ} (ht : 0 < t) :
    ‖Screen.corr (decisionMatrix) t - Screen.corr (Readout.reference h.data) t‖ ≤ (δ₀)/16/t := by
  have hc := Frozen.close_matrix h.cube (hd₀) h.frozen_range
  rw [←Frozen.pinned (hd₀) q.setup.small hc]
  exact Frozen.cost (hd₀) q.setup.small ht _

theorem frozen_stage_principal (j : ℕ) :
    (h.frozenStage j).ref.D = (matrixKinetic h.data.G h.cube).D :=
  congrArg Modes.Kinetic.D ((m.rule W s.grid (decisionMatrix) ⌊A⌋₊).principal
    s.grid s.rolling_good.2.1.1 h.source j)

private theorem frozen_compare_gap {A : Hamiltonian} {a : RealAxis.HeatSymbol} {s δ : ℝ}
    (h : Screen.Lower a (Screen.form A) (time s) δ) (hd : β ≤ δ)
    (v : UnitTorusDomain) :
    β*‖(v:UnitTorusL2)‖^2 ≤
      time s * (⟪a.screened s A v,(v:UnitTorusL2)⟫_ℂ).re := by
  have he : Screen.corr a (time s) = a.L s := by
    rw [time,Screen.corr_radius a (Real.exp_pos _),Real.log_exp,neg_neg]
  have hl := h v
  rw [Screen.level,he,Screen.form,Screen.mass] at hl
  rw [screened_apply,inner_add_left,Complex.add_re]
  refine (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans ?_
  rw [← div_le_iff₀' (time_pos s),mul_div_right_comm]
  exact hl

def frozenContact (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) : Contact (ℕ → Ω) β where
  s := -y
  b := restrictSample (restore_measurable W) (h.frozenStage j)
  a := Readout.reference h.data
  principal := (h.frozen_stage_principal j).trans (matrixKinetic_eq_heat h.cube)
  pos := q.beta
  gap z := frozen_compare_gap (h.frozen_lower hj (restore W z) _ (s.grid.onArc hj hy).before
    (s.grid.onArc hj hy).after) s.step

end Gauge.Room
end Critical.Shield.Method.Vary

