import PaperAlignment.CommonPowerResample

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerVarianceTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm.OffBall.Source Alarm.OffBall.Source.Arc
open Alarm.Mass.Force
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

open ProbabilityTheory

open Topology
variable {hσ : 0 < σ} {hu : σ ≤ 1} 

local instance commonPowerVarianceTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



def secondCost (μ : Measure Ξ) (F : Ξ → Pair → ℂ) (p : Pair) :=
  ∫ z, ‖F z p‖^2 ∂μ

theorem mixed_square (h : Force.Mixed F C) :
    Integrable (fun z : Ξ × Pair => ‖F z.1 z.2‖^2) (μ.prod ρ) := by
  refine (integrable_const (C^2)).mono' (h.meas.norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.bound _ _) _

theorem mixed_integral (h : Force.Mixed F C) :
    Integrable (secondCost μ F) ρ ∧ (∫ p, secondCost μ F p ∂ρ) =
      (∫ z, (∫ p, ‖F z p‖^2 ∂ρ) ∂μ) := by
  have hi := mixed_square (μ := μ) h
  exact ⟨hi.integral_prod_right,(integral_prod_symm _ hi).symm.trans (integral_prod _ hi)⟩

theorem mixed_two (h : Force.Mixed F C) (p : Pair) :
    Integrable (fun z => ‖F z p‖^2) μ := by
  refine (integrable_const (C^2)).mono' (((h.section₁ p).meas.norm.pow_const 2).aestronglyMeasurable)
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.bound _ _) _

theorem covariance_average (h : Force.Mixed F C) (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (p : Quad) : ‖covariance μ F p‖ ≤ secondCost (μ.prod μ) (resample F) p.1 +
      secondCost (μ.prod μ) (resample F) p.2 := by
  have h₀ : ‖covariance μ F p‖ ≤ ‖2*covariance μ F p‖ := by
    rw [norm_mul,Complex.norm_ofNat]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  rw [←resample_integral h μ p] at h₀
  have hh := resample_mixed h
  have ha := mixed_two (μ := μ.prod μ) hh p.1
  have hb := mixed_two (μ := μ.prod μ) hh p.2
  have hc := (hh.section₁ p.1).conjugate.product (hh.section₁ p.2)
  rw [secondCost,secondCost,←integral_add ha hb]
  refine h₀.trans ((norm_integral_le_integral_norm _).trans (integral_mono hc.integrable.norm
    (ha.add hb) (fun z => ?_)))
  rw [norm_mul,Complex.norm_conj]
  change _ ≤ ‖resample F z p.1‖^2+‖resample F z p.2‖^2
  nlinarith only [sq_nonneg (‖resample F z p.1‖-‖resample F z p.2‖),
    sq_nonneg ‖resample F z p.1‖,sq_nonneg ‖resample F z p.2‖]

end Comparison
end Critical.Shield.Reset
