import PaperAlignment.StayScan
import Critical.ScorePlan
import Critical.RadialUnconditional
import Critical.TransitLongScan
import FixedMass.Talenti

/-! No survey or local estimates are assumed here. The parameters, mesh
scheme and cap are fixed before the choice of the physical test and δ. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  [StandardBorelSpace Ω] [Nonempty Ω]
open Alarm MeanPath

theorem T_stay_recorded (β : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup) (A : ℝ), 0 < A ∧
      ∀ {f : UnitTorusL2}, StayProbe f → ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ N in atTop, ∀ p : Record.Point N 2,
      |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 →
      matrixCube p.G (1/Real.sqrt p.i.length) →
      δ ≤ 1 - M P (realEntry (RecordContour.original p φ W) f) →
      |p.c-1| < (Outer.threshold φ+1)*p.g^2/p.i.ε^2 ∧ m.StrictCap W φ q B A p := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,_,make⟩ := Alarm.Selection.make hβ hu W φ hT
  filter_upwards [guard_three W φ β hβ hT,eventually_gt_atTop (0:ℝ)] with B hg hb
  obtain ⟨s,m,hd,hδ,⟨g⟩,hh,ha,_,_⟩ := make B hb
  obtain ⟨K,hK,hm,_,hk⟩ := extended_budget hβ hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  let J := Outer.threshold φ + 1
  have hJ : 0 < J := by unfold J; linarith only [Outer.threshold_nonneg φ]
  obtain ⟨l,hl⟩ := (uniform_closed W φ m 2 (by norm_num) g hb hT).exists
  obtain ⟨a,hta,hm₁⟩ := hl J
  obtain ⟨t,a',ht'⟩ := hta.survey (by norm_num) hb g hh hK hk' (hm₁ K hm)
  refine ⟨s,m,(rateAt l).height φ β J,?_,hg t _ a' hd ha ht'⟩
  unfold Contact.Rates.height
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

end Critical.Shield.Method

