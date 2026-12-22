import PaperAlignment.WaveAnchorMoments
import PaperAlignment.CommonRadial

/-! The matched difference of four mean kernels is represented by
the unsubtracted square estimate and inherits the uniform exterior tail. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorMeanVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

variable (hb : β ≤ 1) {γ : ℝ}

def heatMean (P : ProbabilityMeasure Ω) (p : Reference y) :=
  sampleMean P p.changed zero_lt_one le_rfl

def residueMean (P : ProbabilityMeasure Ω) (p v : Reference y) (hb : β ≤ 1) (u : Pair) :=
  (heatMean P p u - heatMean P v u) -
    (heatMean P (vacantRef p hb) u - heatMean P (vacantRef v hb) u)

theorem mean_residual (P : ProbabilityMeasure Ω) (u : Pair) :
    residueMean P p v hb u = ∫ z, residual p v hb z u ∂supply P := by
  have hi {a : Contact (Space Ω) β} (q : Reference a) :
      Integrable (fun z => paperHeatEntry q.changed zero_lt_one le_rfl z u) (supply P) :=
    legEntry_integrable _ _ _ _
  rw [residueMean,heatMean,heatMean,heatMean,heatMean,sampleMean,sampleMean,sampleMean,sampleMean,
    ←integral_sub (hi p) (hi v),←integral_sub (hi (vacantRef p hb)) (hi (vacantRef v hb)),
    ←integral_sub ((hi p).sub' (hi v)) ((hi (vacantRef p hb)).sub' (hi (vacantRef v hb)))]
  rfl

theorem norm_average_sq {F : Space Ω → ℂ} (h : Integrable F (supply P))
    (h' : Integrable (fun z => ‖F z‖^2) (supply P)) :
    ‖∫ z, F z ∂supply P‖^2 ≤ ∫ z, ‖F z‖^2 ∂supply P := by
  let a := ∫ z, ‖F z‖ ∂supply P
  have hi : Integrable (fun z => ‖F z‖^2+a^2) (supply P) := h'.add (integrable_const _)
  have he := integral_mono (h.norm.const_mul (2*a)) hi (fun z => by
    change 2*a*‖F z‖ ≤ ‖F z‖^2+a^2
    nlinarith only [sq_nonneg (a - ‖F z‖)])
  rw [integral_const_mul,integral_add h' (integrable_const _),integral_const,
    measureReal_univ_eq_one,one_smul] at he
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  unfold a at he
  linarith only [he]

theorem residue_square (P : ProbabilityMeasure Ω)
    (h : Force.Mixed (residual p v hb) B) (u : Pair) :
    ‖residueMean P p v hb u‖^2 ≤ secondCost (supply P) (residual p v hb) u := by
  rw [mean_residual]
  exact norm_average_sq (h.section₁ u).integrable (mixed_two h u)

def AllShort (y : Contact (Space Ω) β) (w C γ : ℝ) :=
  ∀ p : Reference y, Short p.changed zero_lt_one le_rfl w C γ

theorem residue_tail (P : ProbabilityMeasure Ω) (hw : 0 < w) (h : AllShort y w C γ)
    (h' : AllShort (vacant y hb) w C γ) (u : Pair) :
    ‖residueMean P p v hb u‖ ≤ 4*C*Real.exp (-γ*(dist u.1 u.2/w)) := by
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
  exact (add_le_add (add_le_add ((h p).mean P hw u) ((h v).mean P hw u))
    (add_le_add ((h' (vacantRef p hb)).mean P hw u)
      ((h' (vacantRef v hb)).mean P hw u))).trans_eq (by ring)

end Critical.Shield.Reset.Comparison
end
