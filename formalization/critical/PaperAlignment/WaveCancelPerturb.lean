import PaperAlignment.WaveCancelMixed
import PaperAlignment.CommonShiftConstant

/-! A quantitative comparison of variances. The larger variance term on
the right can be taken to be the native one in both directions. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelPerturbFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelPerturbTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

theorem cancel_lp (p : Reference y) (ha : y.a.ω = matrixSymbol G₀)
    (μ : Measure (Space Ω)) [IsProbabilityMeasure μ] :
    MemLp (p.measureAt 1 0) 2 μ := by
  let a := Reference.coefficient y.S 1 0
  have hm : Measurable (p.measureAt 1 0) :=
    (p.actual_zero ha).symm ▸ constant_meas p.changed
  refine MemLp.of_bound hm.aestronglyMeasurable (a^2*(y.S/(β/2))+|a|) (.of_forall fun ω => ?_)
  have he : |(⟪e₀,p.R ω e₀⟫_ℂ).re| ≤ y.S/(β/2) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (((p.R ω).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (p.bound ω) (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,one_mul]
  change ‖a^2 * (⟪e₀,p.R ω e₀⟫_ℂ).re-a‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem cancel_young {a b : ℝ} (ht : 0 < t) :
    |a^2-b^2| ≤ t*b^2 + (1+1/t)*(a-b)^2 := by
  rw [abs_le]
  constructor
  · field_simp
    rw [div_le_iff₀ ht]
    nlinarith only [sq_nonneg (a-b+t*b),mul_nonneg ht.le (sq_nonneg (a-b))]
  · field_simp
    rw [le_div_iff₀ ht]
    nlinarith only [sq_nonneg (a-b-t*b)]

theorem cancel_perturb {X Y : Ξ → ℝ} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (ht : 0 < t) :
    |variance X μ - variance Y μ| ≤ t*variance Y μ + (1+1/t)*variance (X-Y) μ := by
  let a := ∫ r, X r ∂μ
  let b := ∫ r, Y r ∂μ
  have ha := hx.sub (memLp_const (μ := μ) a)
  have hb := hy.sub (memLp_const (μ := μ) b)
  have hi := hx.integrable (by norm_num)
  have hj := hy.integrable (by norm_num)
  have hd := (hx.sub hy).sub (memLp_const (μ := μ) (a-b))
  rw [variance_eq_integral hx.aestronglyMeasurable.aemeasurable,variance_eq_integral hy.aestronglyMeasurable.aemeasurable,
    variance_eq_integral (hx.sub hy).aestronglyMeasurable.aemeasurable]
  erw [integral_sub hi hj,←integral_sub ha.integrable_sq hb.integrable_sq,
    ←integral_const_mul,←integral_const_mul,
    ←integral_add (hb.integrable_sq.const_mul t) (hd.integrable_sq.const_mul (1+1/t))]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (ha.integrable_sq.sub hb.integrable_sq).abs
    ((hb.integrable_sq.const_mul t).add (hd.integrable_sq.const_mul (1+1/t))) ?_)
  intro z
  change |(X z-a)^2-(Y z-b)^2| ≤ t*(Y z-b)^2 + (1+1/t)*((X z-Y z)-(a-b))^2
  rw [show (X z-Y z)-(a-b)=X z-a-(Y z-b) by ring]
  exact cancel_young ht

end Critical.Shield.Reset.Comparison
end
