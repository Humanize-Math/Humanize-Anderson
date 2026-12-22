import PaperAlignment.CommonCovMass

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonCovVarianceTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonCovVarianceTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)

def measuredVariance (P : ProbabilityMeasure Ω) (a : Course (Space Ω) m) (i : ℕ) (t : ℝ) :=
  variance (Alarm.Kernel.constant (courseField a i t)) (supply P)

theorem mass_eq (y : Contact (Space Ω) β) (hy : y.a.ω 0 = 1)
    (hσ : 0 < σ) (hu : σ ≤ 1) (w : Space Ω) :
    mass (paperHeatEntry y hσ hu) w =
      ((y.S^3:ℝ):ℂ)*(Alarm.Kernel.constant y.field w:ℂ) := by
  have he := diagonal hσ hu y w 0
  simp only [wave_zero,one_mul,hy,sub_self,mul_zero,Real.exp_zero,Complex.ofReal_one,mul_one] at he
  have hh : torusOperatorKernelCoeff (y.field w) 0 0 = (Alarm.Kernel.constant y.field w:ℂ) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr y.positive.ne') (y.entry_re w)
  rw [mass,he,hh]

theorem variance_eq (P : ProbabilityMeasure Ω) (h : Bounded y hσ hu C) (hc : 0 ≤ C)
    (hy : y.a.ω 0 = 1) (he : Solution a i t y) :
    (∫ p, covariance (supply P) (paperHeatEntry y hσ hu) p ∂ν₄) =
      ((y.S^6*measuredVariance P a i t:ℝ):ℂ) := by
  have hm : Measurable (Alarm.Kernel.constant y.field) :=
    Complex.continuous_re.measurable.comp
      ((innerSL ℂ (torusOperatorMode 1 (0:Grid 4))).measurable.comp
        (y.field_meas (torusOperatorMode 1 (0:Grid 4))))
  rw [covariance_formula _ (h.mixed hc),measuredVariance,he.field_eq,
    variance_eq_integral hm.aemeasurable,← integral_const_mul,← integral_complex_ofReal]
  simp_rw [mass_eq y hy]
  simp_rw [integral_const_mul ((y.S^3:ℝ):ℂ),integral_complex_ofReal]
  simp_rw [← mul_sub,
    ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg y.positive.le 3),
    mul_pow,Real.norm_eq_abs,sq_abs,← pow_mul]

end Comparison
end Critical.Shield.Reset
