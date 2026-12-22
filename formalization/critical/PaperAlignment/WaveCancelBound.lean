import PaperAlignment.WaveCancelStrip

/-! A bilinear deterministic bound with heat on both legs.
No estimate on the norm of the raw random field occurs. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelBoundTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


def cancelCost (β : ℝ) := 128+128^2/(β/2)

theorem cancelCost_pos (h : 0 < β) : 0 < cancelCost β := by
  unfold cancelCost
  positivity

theorem cancel_middle_bound
    (hG : matrixCube G₀ (1/8)) (ha : y.a.ω = matrixSymbol G₀) (hd : 0 ≤ d)
    (hu : d ≤ 1) (he : ∀ i j, |G₀ i j - p.G i j| ≤ d) (hs : 0 < y.S/16)
    (ω : Space Ω) (f g : UnitTorusL2) :
    ‖⟪f,cancelMiddle p ω g⟫_ℂ‖ ≤ cancelCost β*d/y.S *
      ‖torusFourierHeat (y.S/16) hs.le f‖ * ‖torusFourierHeat (y.S/16) hs.le g‖ := by
  let H : UnitTorusOperator := torusFourierHeat (y.S/16) hs.le
  have ht := y.positive
  have hβ := y.pos
  obtain ⟨U,hb,hU⟩ := marker_strip p hG ha hd he hs
  have hn (z) : ‖U (H z)‖ ≤ (128*d/y.S)*‖H z‖ :=
    (U.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hm (z) : ‖marker p z‖ ≤ (128*d/y.S)*‖H z‖ := by
    rw [hU]
    exact ((H.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (torusFourierHeat_norm_le _ _))).trans (hn z)
  have h₁ : ‖⟪f,marker p g⟫_ℂ‖ ≤ ‖H f‖ * ((128*d/y.S)*‖H g‖) := by
    rw [hU,←torusFourierHeat_inner_symmetric]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hn g) (norm_nonneg _))
  have h₂ : ‖⟪marker p f,p.R ω (marker p g)⟫_ℂ‖ ≤
      (128^2/(β/2))*d/y.S * ‖H f‖ * ‖H g‖ := by
    have hr : ‖p.R ω (marker p g)‖ ≤ y.S/(β/2)*((128*d/y.S)*‖H g‖) :=
      ((p.R ω).le_opNorm _).trans (mul_le_mul (p.bound _) (hm g) (norm_nonneg _) (by positivity))
    refine (norm_inner_le_norm _ _).trans
      ((mul_le_mul (hm f) hr (norm_nonneg _) (by positivity)).trans ?_)
    calc
      _ = ((128^2/(β/2))*d/y.S * ‖H f‖ * ‖H g‖)*d := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hu
  rw [cancelMiddle,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,←marker_sym p f (p.R ω (marker p g))]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  unfold cancelCost H
  ring

theorem cancel_entry_bound
    (hG : matrixCube G₀ (1/8)) (ha : y.a.ω = matrixSymbol G₀) (hd : 0 ≤ d)
    (hu : d ≤ 1) (he : ∀ i j, |G₀ i j - p.G i j| ≤ d) (hs : 0 < y.S/16)
    (ω : Space Ω) (f g : UnitTorusL2) :
    ‖cancelEntry p ω f g‖ ≤ cancelCost β*d*y.S *
      ‖torusFourierHeat (y.S/16) hs.le (y.field ω f)‖ *
      ‖torusFourierHeat (y.S/16) hs.le (y.field ω g)‖ := by
  have ht := y.positive
  have hc := cancelCost_pos y.pos
  refine (cancel_middle_bound p hG ha hd hu he hs ω (K₀ (y.field ω f))
    (K₀ (y.field ω g))).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (cancel_green hs _) (by positivity))
    (cancel_green hs _) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Reset.Comparison
end
