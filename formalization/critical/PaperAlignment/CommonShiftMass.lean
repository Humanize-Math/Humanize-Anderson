import PaperAlignment.CommonSiteMatrix

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonShiftMassTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonShiftMassTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)


theorem difference_mixed (p v : Reference y) (hs : y.S ≤ 1) {d : ℝ} (hd : 0 ≤ d)
    (hh : ∀ i j, |p.G i j - v.G i j| ≤ d) :
    Force.Mixed (fun z u => paperHeatEntry p.changed hσ hu z u -
      paperHeatEntry v.changed hσ hu z u) ((512*(heatConstant σ/β)^2)*d) := by
  refine mixed_of_sections _ (by positivity) (p.entry_near v hσ hu hs hd hh) ?_ ?_
  · intro z
    exact (smear_continuous hσ hu p.changed z).sub (smear_continuous hσ hu v.changed z)
  intro u
  exact (smear_measurable hσ hu p.changed u).sub (smear_measurable hσ hu v.changed u)

theorem mass_difference (p v : Reference y) (ha : y.a.ω 0 = 1) (w : Space Ω) :
    mass (fun z u => paperHeatEntry p.changed hσ hu z u - paperHeatEntry v.changed hσ hu z u) w =
      ((y.S^3:ℝ):ℂ)*((Alarm.Kernel.constant p.changed.field w -
        Alarm.Kernel.constant v.changed.field w:ℝ):ℂ) := by
  have hi (d : Reference y) := (smear_continuous hσ hu d.changed w).integrable_of_hasCompactSupport
    (μ := ρ) (HasCompactSupport.of_compactSpace _)
  rw [mass,integral_sub (hi p) (hi v)]
  change mass (paperHeatEntry p.changed hσ hu) w - mass (paperHeatEntry v.changed hσ hu) w = _
  rw [mass_eq p.changed ha,mass_eq v.changed ha,Complex.ofReal_sub,mul_sub]
  rfl

theorem variance_delta (μ : Measure Ξ) [IsProbabilityMeasure μ] (h : Force.Mixed F C)
    {X : Ξ → ℝ} (hm : Measurable X) {S : ℝ} (hs : 0 < S)
    (he : ∀ w, mass F w = ((S^3:ℝ):ℂ)*(X w:ℂ)) :
    (∫ p, covariance μ F p ∂ν₄) = ((S^6*variance X μ:ℝ):ℂ) := by
  rw [covariance_formula _ h,variance_eq_integral hm.aemeasurable,← integral_const_mul,
    ← integral_complex_ofReal]
  simp_rw [he,integral_const_mul ((S^3:ℝ):ℂ),integral_complex_ofReal]
  simp_rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hs.le 3),mul_pow,Real.norm_eq_abs,sq_abs,← pow_mul]

end Comparison
end Critical.Shield.Reset
