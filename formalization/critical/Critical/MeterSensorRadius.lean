import Critical.AnnulusFrozenExponent
import Critical.TransitSensorWindow

/-! A choice of the spatial width before the list of directions, the mesh,
or the trajectories have been selected. -/

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open Room
local instance meterSensorRadiusFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {q : Plan β}

def lockedWidth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {δ : ℝ} (hd : 0 < δ) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (K c : ℝ) : ℝ :=
  (frozen_window W φ hd B hb K
    (add_nonneg (le_max_left 0 c) (by norm_num : (0:ℝ) ≤ 26))).choose

theorem frozenExponent_history (m : Method q.setup) (K : ℝ) :
    historyExponent m + 61 ≤ frozenExponent q m.H K := by
  rw [frozenExponent_eq]
  linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le]

theorem frozenExponent_nonneg (m : Method q.setup) (K : ℝ) :
    0 ≤ frozenExponent q m.H K :=
  le_trans (add_nonneg (historyExponent_nonneg m) (by norm_num)) (frozenExponent_history m K)

end Critical.Shield.Method.Vary.Gauge.Board
