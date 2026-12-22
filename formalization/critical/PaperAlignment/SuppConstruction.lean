import PaperAlignment.SuppEarlier
import Critical.SpatialRestartCandidate
import Critical.ScoreHeatAligned
import Critical.TransitGateActual

/-! No internal price, rare-event estimate or locality premise remains
for the earlier-boundary part of T:supp on the calibrated heat methods. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance suppConstructionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
open Method.MeanPath Method.Vary Alarm.Selection Gauge.Board
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem paper_supp_earlier {α b β : ℝ} (p : Parameters α b β) :
    ∀ᶠ B in atTop, ∀ l : Alarm.Direct.List, ∀ᶠ n in atTop,
      EarlierSuppression W φ (p.heatCandidate φ W B l n) B := by
  have ht := FixedMass.talenti_sharp_sobolev_four
  let c := pastCharge (p.base φ) (p.weightBound φ)
  have hc : 0 ≤ c := by
    have := pastExponent_pos (p.base φ) (p.weightBound φ)
    unfold c pastCharge
    positivity
  filter_upwards [p.restart_cover φ W ht,
    seed_range (β:=β) φ (Seed.copy W 0) (by norm_num : (0:ℝ) ≤ 2),
    Method.earlier_joint_price W φ p.tiny hc,eventually_gt_atTop (0:ℝ)] with B hr hseed he hb l
  filter_upwards [hr l,calibrated_heat φ W p ht (le_refl _) hb l] with n hcover h
  let m := p.heatCandidate φ W B l n
  let q := p.heatSeed φ W B
  obtain ⟨h₀,_⟩ := h
  obtain ⟨family⟩ := h₀.family
  have hh : 103 < m.H := by unfold m; rw [h₀.score]; norm_num
  have hg := gate_gauges m h₀.step hseed
  refine earlier_suppression W φ m hb family (p.heatCandidate_localized φ W B l n)
    hcover hh h₀.gap.le p.tiny hg ?_
  have hprice : pastCharge m (p.weightBound φ) = c := by
    unfold c pastCharge pastExponent m
    rw [p.heatCandidate_exponent φ W B l n]
  rw [hprice]
  exact he q m family hh h₀.gap.le

#print axioms paper_supp_earlier
end Critical.Trajectory.Chart
