import PaperAlignment.EarlierDriftTest
import PaperAlignment.EarlierDriftMasks

/-! The same conditional resampling controls all earlier levels even for distances well below the full dependence range. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open RealAxis.HeatSymbol


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar



open Tangent Tangent.Cylindrical Tangent.Even.Pieces
variable [StandardBorelSpace Ω]

open Shot.Thermal Board
theorem earlier_drift_inputs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ (D : ℝ) (g : EarlierDrift), 1 ≤ D ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {R U : ℝ}, D*Real.exp t ≤ R →
      R + m.padding φ h.data.i s.grid j ≤ U →
      ∀ᵐ p ∂twins W (testing U x), g.test h hj.le ht R x p.1 p.2 := by
  obtain ⟨D,C,η,hD,hC,hη,hf⟩ := earlier_raw_inputs W φ m B hp
  obtain ⟨M,θ,hM,hθ,hm⟩ := paired_amounts W φ m B hp
  obtain ⟨L,κ,γ,α,hL,hκ,hγ,hα,hg⟩ := earlier_drift_return q hC hη hM (half_pos hθ)
  let g : EarlierDrift := ⟨L,κ,γ,α,hL,hκ,hγ,hα⟩
  refine ⟨max D 8,g,hD.trans (le_max_left _ _),?_⟩
  filter_upwards [hf,hm,eventually_ge_atTop (2:ℝ)] with A hf hm hA s w h j hj t ht hs x R U hR hu
  have hr := Real.exp_pos t
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left D 8) hr.le).trans hR
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right D 8) hr.le).trans hR
  have h₃ : 0 ≤ R := by linarith only [h₂,hr]
  filter_upwards [hf h hj ht hs h₁ hu,h.twin_region hj x hu] with p hf hh i hi u h₀ b a hb y hy hz hz'
  have ha := hg h hi hj.le h₀ ht hA hs hb y p.1 hz
  have hb' := hg h hi hj.le h₀ ht hA hs hb y p.2 hz'
  refine ⟨ha.1,hb'.1,ha.2 h₃ p.2 hz' ?_ ?_⟩
  · rw [norm_sub_rev]
    exact hf.2 y hy
  intro l hl
  exact (hm h hj).earlier_inner hj hM hθ hh ht h₂ hy l (Finset.mem_Ico.mp hl).2

#print axioms earlier_drift_inputs
end Room
end Gauge
end Critical.Shield.Method.Vary