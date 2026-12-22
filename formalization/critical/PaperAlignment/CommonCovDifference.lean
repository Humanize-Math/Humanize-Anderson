import PaperAlignment.CommonCovTail
import Critical.ContactScalarVariance
import Critical.ContactVolumeCenter

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonCovDifferenceTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonCovDifferenceTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)

theorem mixed_of_sections (V : Ξ → Pair → ℂ) (hc : 0 ≤ C)
    (h : ∀ z p, ‖V z p‖ ≤ C) (h₁ : ∀ z, Continuous (V z))
    (h₂ : ∀ p, Measurable (fun z => V z p)) : Force.Mixed V C := by
  refine ⟨?_,hc,h⟩
  have he : Measurable (Function.uncurry (fun p z => V z p)) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun p z => V z p) h₁ h₂
  exact he.comp measurable_swap

theorem Bounded.mixed (h : Bounded y hσ hu C) (hc : 0 ≤ C) :
    Force.Mixed (paperHeatEntry y hσ hu) C :=
  mixed_of_sections _ hc h (smear_continuous hσ hu y) (smear_measurable hσ hu y)

theorem scalar_product {x y u v : ℂ} (hy : ‖y‖ ≤ C) (hu : ‖u‖ ≤ C) :
    ‖conj x*y-conj u*v‖ ≤ C*‖x-u‖ + C*‖y-v‖ := by
  rw [show conj x*y-conj u*v = (conj x-conj u)*y + conj u*(y-v) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,← map_sub,Complex.norm_conj,mul_comm]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  · rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

theorem covariance_cost (hf : Force.Mixed F C) (hh : Force.Mixed H C) (p : Quad)
    (he : ∀ a : Pair, (∫ z, ‖F z a-H z a‖ ∂μ) ≤ D) :
    ‖covariance μ F p - covariance μ H p‖ ≤ 4*C*D := by
  have hn := hf.nonneg
  have hi (a : Pair) : Integrable (fun z => ‖F z a-H z a‖) μ :=
    ((hf.section₁ a).integrable.sub' (hh.section₁ a).integrable).norm
  have hl (a : Pair) :
      ‖(∫ z, F z a ∂μ)-(∫ z, H z a ∂μ)‖ ≤ D := by
    rw [← integral_sub (hf.section₁ a).integrable (hh.section₁ a).integrable]
    exact (norm_integral_le_integral_norm _).trans (he a)
  have he' : ‖(∫ z, conj (F z p.1)*F z p.2 ∂μ)-(∫ z, conj (H z p.1)*H z p.2 ∂μ)‖ ≤
      C*D+C*D := by
    have h₁ := (hf.section₁ p.1).conjugate.product (hf.section₁ p.2)
    have h₂ := (hh.section₁ p.1).conjugate.product (hh.section₁ p.2)
    have h₃ := (hi p.1).const_mul C
    have h₄ := (hi p.2).const_mul C
    rw [← integral_sub h₁.integrable h₂.integrable]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (h₁.integrable.sub' h₂.integrable).norm (h₃.add'' h₄)
        (fun z => scalar_product (hf.bound z _) (hh.bound z _))).trans ?_)
    rw [integral_add h₃ h₄,integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (he _) hn) (mul_le_mul_of_nonneg_left (he _) hn)
  unfold covariance
  rw [sub_sub_sub_comm,integral_conj,integral_conj]
  refine (norm_sub_le _ _).trans ((add_le_add he' ?_).trans_eq
    (show C*D+C*D+(C*D+C*D)=4*C*D by ring))
  exact (scalar_product ((hf.average μ).size _) ((hh.average μ).size _)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hl _) hn) (mul_le_mul_of_nonneg_left (hl _) hn))

end Comparison
end Critical.Shield.Reset
