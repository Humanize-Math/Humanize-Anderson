import PaperAlignment.WaveCancelSymbol
import PaperAlignment.WaveCancelConstant

/-! Symmetric heat factorization of the correction difference. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelStripFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelStripTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


theorem marker_strip
    (hG : matrixCube G₀ (1/8)) (ha : y.a.ω = matrixSymbol G₀) (hd : 0 ≤ d)
    (he : ∀ i j, |G₀ i j - p.G i j| ≤ d) (hs : 0 < y.S/16) :
    ∃ U : UnitTorusOperator, ‖U‖ ≤ 128*d/y.S ∧ ∀ f : UnitTorusL2, marker p f =
      torusFourierHeat (y.S/16) hs.le (U (torusFourierHeat (y.S/16) hs.le f)) := by
  let a (k : Grid 4) : ℂ := ↑(correctionSymbol y.S (y.a.ω k) -
    correctionSymbol y.S (p.heat.ω k))
  let D (k : Grid 4) := a k / (Real.exp (-(y.S/16)*frequency k):ℂ)^2
  have ht := y.positive
  have hb (k) : ‖D k‖ ≤ 128*d/y.S := by
    unfold D a
    rw [norm_div,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      div_le_iff₀ (sq_pos_of_pos (Real.exp_pos _)),sq,← Real.exp_add,
      Real.norm_eq_abs,ha]
    refine (cancel_symbol hG p.cube ht hd he k).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith only [mul_nonneg ht.le (frequency_nn k)])) (by positivity)
  refine ⟨torusFourierMultiplier D (by positivity) hb,
    torusFourierMultiplier_norm_le _ _ _,fun f => ?_⟩
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [marker,ContinuousLinearMap.sub_apply,RealAxis.HeatSymbol.L,map_sub,
    lp.coeFn_sub,Pi.sub_apply,torusFourierMultiplier_repr,torusFourierHeat_repr,torus_symbol,
    show time y.s = y.S from rfl,D,a,Complex.ofReal_sub]
  have hn : (Real.exp (-(y.S/16)*frequency k):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  field_simp
  ring

theorem cancel_green (hs : 0 < y.S/16) (f : UnitTorusL2) :
    ‖torusFourierHeat (y.S/16) hs.le (K₀ f)‖ ≤
      y.S * ‖torusFourierHeat (y.S/16) hs.le f‖ := by
  have he : torusFourierHeat (y.S/16) hs.le (K₀ f) =
      K₀ (torusFourierHeat (y.S/16) hs.le f) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold shortGreen
    rw [torusFourierHeat_repr,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
      torusFourierHeat_repr,mul_left_comm]
  rw [he]
  have hk : ‖K₀‖ ≤ y.S := torusFourierMultiplier_norm_le _ _ _
  exact ((K₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

end Critical.Shield.Reset.Comparison
end
