import PaperAlignment.CommonPowerVariance
import PaperAlignment.CommonPowerBall

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonPowerCutTorusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance commonPowerCutTorusProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {μ : Measure Ξ} [IsProbabilityMeasure μ] {F H : Ξ → Pair → ℂ}
local notation "ν₄" => (Measure.prod ρ ρ)



theorem price_first {g : Pair → ℝ} (hg : ∀ x, 0 ≤ g x) (T : ℝ) (p : Quad) :
    0 ≤ insidePrice g T p := by
  have hh (q : Quad) : 0 ≤ insidePair g (2*T) q := by
    unfold insidePair
    split
    · exact hg _
    exact le_rfl
  exact add_nonneg (hh _) (hh _)

theorem price_near {g : Pair → ℝ} {T : ℝ} {p : Quad} (hp : diameter p < T) :
    insidePrice g T p = g p.1 + g p.2 := by
  obtain ⟨hl,hh⟩ := max_lt_iff.mp hp
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hh
  have hT : T < 2*T := by linarith only [lt_of_le_of_lt dist_nonneg ha]
  have h₀ : dist p.2.1 p.1.1 < T := by rw [dist_comm]; exact ha
  have h₁ : dist p.2.1 p.1.2 < 2*T :=
    (dist_triangle _ p.1.1 _).trans_lt ((add_lt_add h₀ hl).trans_eq (two_mul _).symm)
  simp only [insidePrice,insidePair,Prod.swap,ha.trans hT,hb.trans hT,h₀.trans hT,h₁,
    true_and,if_true]

theorem cut_cost (h : Force.Mixed F C) (hf : Falls μ F w A γ)
    (hw : 0 < w) (hA : 0 ≤ A) (hγ : 0 < γ) (M : ℝ) (p : Quad) :
    ‖covariance μ F p‖ ≤ insidePrice (secondCost (μ.prod μ) (resample F)) (M*w) p +
      (A*Real.exp (-(γ/2)*M))*Real.exp (-(γ/2*(diameter p/w))) := by
  by_cases hp : diameter p < M*w
  · rw [price_near hp]
    exact (covariance_average h μ p).trans (le_add_of_nonneg_right (by positivity))
  refine (hf p).trans (le_trans ?_ (le_add_of_nonneg_left
    (price_first (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ _)))
  rw [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hw).mpr (le_of_not_gt hp)) hγ.le]

theorem cut_integral (hγ : 0 < γ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ {w C A M : ℝ}, 0 < w → 0 < M → 0 ≤ A →
      ∀ {F : Ξ → Pair → ℂ}, Force.Mixed F C → Falls μ F w A γ →
      ‖∫ p, covariance μ F p ∂ν₄‖ ≤
        2*(2*(2*(M*w)))^8*(∫ u, secondCost (μ.prod μ) (resample F) u ∂ρ) +
          (A*Real.exp (-(γ/2)*M))*(U*w^12) := by
  obtain ⟨U,hU,hu⟩ := radial_three (half_pos hγ)
  refine ⟨U,hU,?_⟩
  intro w C A M hw hM hA F hh hf
  obtain ⟨hi,hj⟩ := hu hw
  have hm : Measurable (secondCost (μ.prod μ) (resample F)) :=
    (((resample_mixed hh).meas.norm.pow_const 2).stronglyMeasurable.integral_prod_left
      (μ := μ.prod μ)).measurable
  obtain ⟨hk,hl⟩ := inside_price (mixed_integral (resample_mixed hh)).1 hm
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (mul_pos hM hw)
  have he := hi.const_mul (A*Real.exp (-(γ/2)*M))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (covariance_integrable μ hh).norm
    (hk.add'' he) (cut_cost hh hf hw hA hγ M)).trans ?_)
  rw [integral_add hk he,integral_const_mul]
  exact add_le_add hl (mul_le_mul_of_nonneg_left hj (by positivity))

end Comparison
end Critical.Shield.Reset
