import PaperAlignment.CommonShiftMass
import PaperAlignment.CommonShiftRadial

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonShiftNormTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonShiftNormTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)


theorem variance_lower_perturbation {X Y : Ξ → ℝ} (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    variance X μ ≤ (3/2)*variance Y μ + 3*variance (X-Y) μ := by
  let a := ∫ r, X r ∂μ
  let b := ∫ r, Y r ∂μ
  have ha := hx.sub (memLp_const (μ := μ) a)
  have hb := hy.sub (memLp_const (μ := μ) b)
  have hi := hx.integrable (by norm_num)
  have hj := hy.integrable (by norm_num)
  have hd := (hx.sub hy).sub (memLp_const (μ := μ) (a-b))
  rw [variance_eq_integral hx.aestronglyMeasurable.aemeasurable,variance_eq_integral hy.aestronglyMeasurable.aemeasurable,
    variance_eq_integral (hx.sub hy).aestronglyMeasurable.aemeasurable]
  erw [integral_sub hi hj,
    ←integral_const_mul,←integral_const_mul,←integral_add (hb.integrable_sq.const_mul (3/2))
      (hd.integrable_sq.const_mul 3)]
  refine integral_mono ha.integrable_sq
    ((hb.integrable_sq.const_mul (3/2)).add (hd.integrable_sq.const_mul 3)) ?_
  intro z
  change (X z-a)^2 ≤ (3/2)*(Y z-b)^2 + 3*((X z-Y z)-(a-b))^2
  nlinarith only [sq_nonneg ((Y z-b)-2*((X z-Y z)-(a-b)))]

theorem variance_norm (hγ : 0 < γ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {w C A S : ℝ}, 0 < w → S = w^2 → 0 ≤ A →
      ∀ {F : Ξ → Pair → ℂ} {X : Ξ → ℝ}, Measurable X → Force.Mixed F C →
      Falls μ F w A γ → (∀ z, mass F z = ((S^3:ℝ):ℂ)*(X z:ℂ)) →
      variance X μ ≤ A*U := by
  obtain ⟨U,hU,hu⟩ := radial_three hγ
  refine ⟨U,hU,?_⟩
  intro w C A S hw hs hA F X hm hF hf he
  obtain ⟨hi,hj⟩ := hu hw
  have h₀ := (norm_integral_le_integral_norm (covariance μ F) (μ := ν₄)).trans
    (integral_mono (covariance_integrable μ hF).norm (hi.const_mul A) hf)
  rw [variance_delta μ hF hm (hs.symm ▸ sq_pos_of_pos hw) he,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (by rw [hs]; positivity : 0 ≤ S) 6),
    integral_const_mul,hs,← pow_mul] at h₀
  apply (le_abs_self _).trans
  apply le_of_mul_le_mul_left _ (pow_pos hw 12)
  exact h₀.trans ((mul_le_mul_of_nonneg_left hj hA).trans_eq (by ring))

end Comparison
end Critical.Shield.Reset
