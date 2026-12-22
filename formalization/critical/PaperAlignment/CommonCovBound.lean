import PaperAlignment.CommonCovVariance
import PaperAlignment.CommonCovBall

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonCovBoundTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonCovBoundTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)

omit [IsProbabilityMeasure μ] in
theorem Falls.far (h : Falls μ F r A γ) (hr : 0 < r) (ha : 0 ≤ A) (hg : 0 < γ)
    {p : Quad} (hp : M^2*r ≤ diameter p) :
    ‖covariance μ F p‖ ≤ A*Real.exp (-γ*M^2) := by
  rw [neg_mul]
  exact (h p).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr hp) hg.le))) ha)

theorem covariance_integral (hf : Force.Mixed F C) (hh : Force.Mixed H C)
    (hy : Falls μ F r A γ) (hz : Falls μ H r A γ)
    (hr : 0 < r) (ha : 0 ≤ A) (hg : 0 < γ) (hM : 0 < M) (hD : 0 ≤ D)
    (he : ∀ a : Pair, (∫ z, ‖F z a-H z a‖ ∂μ) ≤ D) :
    ‖(∫ p, covariance μ F p ∂ν₄) - (∫ p, covariance μ H p ∂ν₄)‖ ≤
      (2*(M^2*r))^12*(4*C*D) + 2*A*Real.exp (-γ*M^2) := by
  have hn := hf.nonneg
  have h₁ := covariance_integrable μ hf
  have h₂ := covariance_integrable μ hh
  have h₃ : Integrable (fun _ : Quad => 2*A*Real.exp (-γ*M^2)) ν₄ := integrable_const _
  obtain ⟨hi,hg'⟩ := quad_volume (show 0 < M^2*r by positivity) (show 0 ≤ 4*C*D by positivity)
  rw [← integral_sub h₁ h₂]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (h₁.sub' h₂).norm
    (hi.add'' h₃) (fun p => ?_)).trans ?_)
  · rw [quadFee]
    split
    · exact (covariance_cost hf hh p he).trans (le_add_of_nonneg_right (by positivity))
    next hp =>
      rw [zero_add]
      exact (norm_sub_le _ _).trans ((add_le_add (hy.far hr ha hg (le_of_not_gt hp))
        (hz.far hr ha hg (le_of_not_gt hp))).trans_eq (by ring))
  rw [integral_add hi h₃,integral_const,measureReal_univ_eq_one,one_smul]
  exact add_le_add hg' le_rfl

theorem fourth_tail (hr : Real.exp (-6*M) ≤ r^2) (hm : 0 ≤ M) (hg : 84 ≤ γ*M) :
    Real.exp (-γ*M^2) ≤ (r^2)^6 * (r^2 * Real.exp (-(γ/2)*M^2)) := by
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hr 6)
    (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le) (by positivity) (by positivity))
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hg hm]

def variancePrice (C A γ r M D : ℝ) :=
  r^2 * (2^12*M^24*(4*C*D) + 2*A*Real.exp (-(γ/2)*M^2))

theorem variance_bound (hy : Bounded y hσ hu C) (hz : Bounded z hσ hu C)
    (P : ProbabilityMeasure Ω) (hy' : y.a.ω 0 = 1) (hz' : z.a.ω 0 = 1)
    (ha' : Solution a i t y) (hb' : Solution b j t z)
    (hf : Falls (supply P) (paperHeatEntry y hσ hu) r A γ)
    (hh : Falls (supply P) (paperHeatEntry z hσ hu) r A γ)
    (hr : 0 < r) (hC : 0 ≤ C) (hA : 0 ≤ A) (hγ : 0 < γ) (hM : 0 < M)
    (hD : 0 ≤ D) (hs : y.S = r^2) (hs' : z.S = r^2)
    (hl : Real.exp (-6*M) ≤ r^2) (hg : 84 ≤ γ*M)
    (h : ∀ p : Pair,
      (∫ w, ‖paperHeatEntry y hσ hu w p - paperHeatEntry z hσ hu w p‖ ∂supply P) ≤ r^2*D) :
    |measuredVariance P a i t - measuredVariance P b j t| ≤ variancePrice C A γ r M D := by
  have he := covariance_integral (hy.mixed hC) (hz.mixed hC) hf hh hr hA hγ hM
    (show 0 ≤ r^2*D by positivity) h
  rw [variance_eq P hy hC hy' ha',variance_eq P hz hC hz' hb',← Complex.ofReal_sub,hs,hs',
    ← mul_sub,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r^2)^6)] at he
  apply le_of_mul_le_mul_left _ (show 0 < (r^2)^6 by positivity)
  refine he.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (fourth_tail hl hM.le hg) (by positivity : 0 ≤ 2*A))).trans_eq ?_)
  unfold variancePrice
  ring

end Comparison
end Critical.Shield.Reset
