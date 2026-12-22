import PaperAlignment.WaveCancelSource
import PaperAlignment.WaveCancelMass

/-! A deterministic bound and joint measurability for the cancelled test.
The bound may depend on the heat time. It is used only for Fubini. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelMixedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelMixedTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


open Gauge.Board Gauge.Shot

theorem cancelMiddle_norm (ω : Space Ω) : ‖cancelMiddle p ω‖ ≤
    ‖marker p‖ + ‖marker p‖ * (y.S/(β/2)) * ‖marker p‖ := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (p.bound _) (norm_nonneg _))) (norm_nonneg _))))

theorem cancelNative_bound (hv : v.heat = y.a) (hs : 0 < y.S/16) (hw : 0 < w)
    (hu : w ≤ 1) (hπ : 2*Real.pi*w ≤ 1) (hS : y.S = w^2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω x,
      ‖K₀ (y.field ω (physicalHeatVector hs x))‖ ≤ B := by
  obtain ⟨G,hG,ha,_⟩ := v.near
  obtain ⟨D,γ,hD,_,hh⟩ := Alarm.diagonal_tail (show (0:ℝ)<1/16 by norm_num) (1/16)
  have he : 1/16*w^2 = y.S/16 := by rw [hS]; ring
  have ht := y.positive
  have hβ := y.pos
  have hi := pow_le_one₀ hw.le hu (n:=2)
  have hf (x) : ‖windowSource y x‖ ≤ D*w⁻¹^4 := by
    rw [window_source_eq y ha hS (ht:=hs) rfl]
    exact (hh hw hu hπ hs he.le he.ge (by linarith only [hS,hi,ht]) hG x).1
  refine ⟨(y.S/(β/2)+‖K₀‖)*(D*w⁻¹^4),by positivity,fun ω x => ?_⟩
  rw [cancelNative v hv ω hs,←window_inverse y x,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (((v.R ω).le_opNorm _).trans (mul_le_mul (v.bound _) (hf x) (norm_nonneg _) (by positivity)))
    (((K₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _))))

theorem cancel_mixed (hv : v.heat = y.a) (hs : 0 < y.S/16) (hw : 0 < w)
    (hu : w ≤ 1) (hπ : 2*Real.pi*w ≤ 1) (hS : y.S = w^2) :
    ∃ B : ℝ, Force.Mixed (cancelKernel p hs) B := by
  obtain ⟨B,hB,hk⟩ := cancelNative_bound v hv hs hw hu hπ hS
  have ht := y.positive
  have hβ := y.pos
  let L := ‖marker p‖ + ‖marker p‖ * (y.S/(β/2)) * ‖marker p‖
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨y.S^3*(B*(L*B)),mixed_of_sections _ (by positivity) ?_ ?_ ?_⟩
  · intro ω u
    rw [cancelKernel,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg ht.le 3)]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul (hk ω u.1) ?_ (norm_nonneg _) hB)) (by positivity)
    exact ((cancelMiddle p ω).le_opNorm _).trans
      (mul_le_mul (cancelMiddle_norm p ω) (hk ω u.2) (norm_nonneg _) hL)
  · intro ω
    rw [funext (cancel_smear p hs ω)]
    exact continuous_const.mul (continuous_physicalHeatSmoothedKernel hs _)
  · intro u
    exact measurable_const.mul (cancelEntry_meas p _ _)

end Critical.Shield.Reset.Comparison
end
