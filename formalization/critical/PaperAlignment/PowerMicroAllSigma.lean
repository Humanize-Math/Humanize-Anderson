import PaperAlignment.PowerMicroNormed
import PaperAlignment.PowerMicroAll
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room

open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance microRatioTotalStatementInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open MeanPath Alarm.OffBall Spatial

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Board Tangent.Even Tangent.Even.Pieces Alarm.OffBall.Source

theorem T_small_all_sigma (σ₀ : ℝ) (hσ : 0 < σ₀) (hlim : σ₀ < 1/32)
    (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) (N Q:ℝ) :
    letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
      ∀ (s : Gauge W φ m B A) (x : Trajectory.Body),
        Trajectory.Body.Safe β J A x → Through (s.sample x) P (-β*A) R →
        ∃ h : s.Room (-A,x,0),
        (∀ j < s.grid.k, ∀ (i : Fin (s.grid.tiles j).n) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (Real.sqrt (s.grid.t (j+1))/A^20) →
          Cloud.SmallConclusion ν₀ (rawInfo W U).space (h.alarmCell j i) A N Q) ∧
        ∀ {j : ℕ} {t : ℝ} (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j),
          t ≤ -β*A →
          ∀ (p : UnitTorus × UnitTorus) (y : UnitTorus) (U : Set UnitTorus),
          U ⊆ Metric.closedBall y (Real.exp t/A^20) →
          Cloud.SmallConclusion ν₀ (rawInfo W U).space
            {z | A^(-1/8:ℝ) < entrySizeRatio (h.contact hj ht) p (Real.exp t) z} A N Q := by
  letI : HeatRatio := ⟨σ₀,hσ,hlim.le⟩
  exact T_small_all W φ β hβ hu N Q

end Critical.Shield.Method.Vary.Gauge.Room
end
