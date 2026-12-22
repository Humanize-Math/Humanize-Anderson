import PaperAlignment.CommonPowerPairs
import PaperAlignment.CommonShiftNorm
import PaperAlignment.CommonShiftScaled

/-! Interpolate pointwise second moments of the local test with
spatial decay before extracting its constant coefficient. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelGainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelGainTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


variable {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
  {F : Ξ → Pair → ℂ} {A γ θ : ℝ}

theorem cancel_resample (hm : Force.Mixed F C) (u : Pair)
    (h : Arc.Moment μ 2 (fun z => ‖F z u‖) D) :
    secondCost (μ.prod μ) (resample F) u ≤ 4 * D^2 := by
  simp only [Arc.Moment,abs_of_nonneg (norm_nonneg _)] at h
  obtain ⟨hi,he⟩ := mean_of_pair h.1
  refine (integral_mono (mixed_two (resample_mixed hm) u) (hi.const_mul 2)
    (fun z => ?_)).trans ?_
  · refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (F z.1 u) (F z.2 u)) 2).trans ?_
    change _ ≤ 2*(‖F z.1 u‖^2+‖F z.2 u‖^2)
    nlinarith only [sq_nonneg (‖F z.1 u‖-‖F z.2 u‖)]
  rw [integral_const_mul,he]
  linarith only [h.2]

theorem cancel_falls (hm : Force.Mixed F C) (ha : 0 ≤ A)
    (hθ : 0 ≤ θ) (hu : θ ≤ 1) (hf : Falls μ F w A γ)
    (h : ∀ u, Arc.Moment μ 2 (fun z => ‖F z u‖) D) :
    Falls μ F w ((8*D^2)^θ*A^(1-θ)) (γ*(1-θ)) := by
  intro u
  have hn := (covariance_average hm μ u).trans
    ((add_le_add (cancel_resample hm _ (h u.1))
      (cancel_resample hm _ (h u.2))).trans_eq (show 4*D^2+4*D^2=8*D^2 by ring))
  refine (powers_bound (norm_nonneg _) hθ hu hn (hf u)).trans_eq ?_
  rw [Real.mul_rpow ha (Real.exp_pos _).le,← Real.exp_mul,
    show -(γ*(diameter u/w))*(1-θ)=-(γ*(1-θ)*(diameter u/w)) by ring,mul_assoc ((8*D^2)^θ)]

theorem cancel_gain (hθ : 0 ≤ θ) (hu : θ < 1) (hγ : 0 < γ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {w C A S D : ℝ}, 0 < w → S = w^2 → 0 ≤ A →
      ∀ {F : Ξ → Pair → ℂ} {X : Ξ → ℝ}, Measurable X → Force.Mixed F C →
      Falls μ F w A γ → (∀ z, mass F z = ((S^3:ℝ):ℂ)*(X z:ℂ)) →
      (∀ u, Arc.Moment μ 2 (fun z => ‖F z u‖) D) →
      variance X μ ≤ (8*D^2)^θ*A^(1-θ)*U := by
  obtain ⟨U,hU,hh⟩ := variance_norm (μ := μ) (mul_pos hγ (sub_pos.mpr hu))
  refine ⟨U,hU,?_⟩
  intro w C A S D hw hs ha F X hm hF hf he h
  exact hh hw hs (by positivity) hm hF (cancel_falls hF ha hθ hu.le hf h) he

end Critical.Shield.Reset.Comparison
end
