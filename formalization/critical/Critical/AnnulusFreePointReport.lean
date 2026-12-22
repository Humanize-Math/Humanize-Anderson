import Critical.AnnulusFreeTwinEntry

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance whirlCellSampleReportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlCellSampleReportVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {n : ℕ} {N θ : ℝ} (v : View n N θ)


variable [NeZero n]


local notation "t₀" => 1/(n:ℝ)
local notation "E₀" => α × α


theorem point_report (h : v.old = (t₀)^2) (ℓ : ℝ)
    (x : UnitTorus) (i : Cell n) (p : E₀) (T : K) :
    ‖v.pointForm ℓ x i p T‖ ≤ testCost ℓ *
      ‖Reading.report v.active T (baseAt x i p)‖ := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have ht := v.active
  rw [Real.norm_eq_abs]
  refine v.pointForm_le ℓ x i p T (norm_nonneg _) ((Complex.abs_re_le_norm _).trans ?_)
  change ‖v.kernel T (baseAt x i p)‖ ≤ ‖(((v.old^3:ℝ):ℂ)*v.kernel T (baseAt x i p))‖/(t₀)^6
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),show (t₀)^6 = v.old^3 by rw [h];ring,
    mul_div_cancel_left₀ _ (show v.old^3 ≠ 0 by positivity)]

theorem point_size (h : v.old = (t₀)^2) (ℓ : ℝ)
    (x : UnitTorus) (i : Cell n) (p : E₀) (T : K) :
    ‖v.pointForm ℓ x i p T‖ ≤
      Reading.report_bound.choose * testCost ℓ * v.old * ‖T‖ := by
  have hu : v.old ≤ 1 := by linarith only [v.spans,v.small]
  exact (v.point_report h ℓ x i p T).trans ((mul_le_mul_of_nonneg_left
    (Reading.report_bound.choose_spec.2 v.active hu T _) (testCost_nn ℓ)).trans_eq (by ring))

end Critical.Tangent.FreeSum.View
