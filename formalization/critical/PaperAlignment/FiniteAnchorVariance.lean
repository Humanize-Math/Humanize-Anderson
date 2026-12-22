import PaperAlignment.CommonShiftNorm

noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance finiteAnchorVarianceTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance finiteAnchorVarianceTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



theorem variance_weight {X Y : Ξ → ℝ} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    {t : ℝ} (ht : 0 ≤ t) :
    t * |variance X μ - variance Y μ| ≤ t^2 * variance X μ + (1+t)*variance (X-Y) μ := by
  let a := ∫ r, X r ∂μ
  let b := ∫ r, Y r ∂μ
  have ha := hx.sub (memLp_const (μ := μ) a)
  have hb := hy.sub (memLp_const (μ := μ) b)
  have hi := hx.integrable (by norm_num)
  have hj := hy.integrable (by norm_num)
  have hd := (hx.sub hy).sub (memLp_const (μ := μ) (a-b))
  rw [variance_eq_integral hx.aestronglyMeasurable.aemeasurable,variance_eq_integral hy.aestronglyMeasurable.aemeasurable,
    variance_eq_integral (hx.sub hy).aestronglyMeasurable.aemeasurable]
  erw [integral_sub hi hj,← integral_sub ha.integrable_sq hb.integrable_sq,
    ← integral_const_mul,← integral_const_mul,← integral_add (ha.integrable_sq.const_mul (t^2))
      (hd.integrable_sq.const_mul (1+t))]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) ht).trans ?_
  rw [←integral_const_mul]
  refine integral_mono ((ha.integrable_sq.sub hb.integrable_sq).abs.const_mul t)
    ((ha.integrable_sq.const_mul (t^2)).add (hd.integrable_sq.const_mul (1+t))) ?_
  intro z
  change t*|(X z-a)^2-(Y z-b)^2| ≤ t^2*(X z-a)^2+(1+t)*((X z-Y z)-(a-b))^2
  rw [← abs_of_nonneg ht,←abs_mul,abs_of_nonneg ht,abs_le]
  constructor
  · linarith only [sq_nonneg (t*(X z-a)+((X z-Y z)-(a-b)))]
  · linarith only [sq_nonneg (t*(X z-a)-((X z-Y z)-(a-b))),
      mul_nonneg ht (sq_nonneg ((X z-Y z)-(a-b)))]

end Comparison
end Critical.Shield.Reset
