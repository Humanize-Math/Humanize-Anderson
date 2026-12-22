import Critical.AnnulusFreeZone
import Critical.AnnulusPointPrice

noncomputable section
namespace Critical.Tangent.FreeSum.View
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance whirlCellSamplePriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlCellSamplePriceVolume :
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

def testCost (ℓ : ℝ) : ℝ := (2*(|ℓ|+1))^4

theorem testCost_nn (ℓ : ℝ) : 0 ≤ testCost ℓ := by unfold testCost; positivity

theorem window_mass (ℓ : ℝ) :
    (π₀).real (patch (t₀) ℓ 0) ≤ testCost ℓ*(t₀)^8 := by
  let y := (|ℓ|+1)*(t₀)
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have ht : 0 < (t₀) := by positivity
  have hu : (t₀) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast NeZero.pos n)
  have hv : patch (t₀) ℓ 0 ⊆ ball (0:α) ((t₀)/2) ×ˢ ball (0:α) y := by
    intro p hp
    refine ⟨hp.1,mem_ball.mpr <| lt_of_le_of_lt (dist_triangle p.2 p.1 0) ?_⟩
    rw [dist_comm p.2 p.1]
    unfold y
    linarith only [hp.1,hp.2,mul_le_mul_of_nonneg_right (le_abs_self ℓ) ht.le,ht]
  have hb : (σ).real (ball 0 y) ≤ (2*y)^4 := by
    rcases le_or_gt y (1/2) with hy|hy
    · exact (Seed.ball_small _ (show 0 < y by unfold y; positivity) hy).le
    refine (measureReal_mono (subset_univ _)).trans ?_
    rw [measureReal_univ_eq_one]
    exact one_le_pow₀ (by linarith)
  refine (measureReal_mono hv).trans ?_
  rw [measureReal_prod_prod,Seed.ball_small _ (by positivity)
    (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2))]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  unfold y testCost
  ring

/-- A point of the heat kernel, normalized to the volume of the averaging region. -/
def pointForm (ℓ : ℝ) (x : UnitTorus) (i : Cell n) (p : E₀) : K →L[ℝ] ℝ :=
  (π₀).real (patch (t₀) ℓ 0) • (((t₀)^2)⁻¹ • Complex.reCLM.comp
    ((v.globalEntry (baseAt x i p)).restrictScalars ℝ))

omit [NeZero n] in
theorem pointForm_apply (ℓ : ℝ) (x : UnitTorus) (i : Cell n) (p : E₀) (T : K) :
    v.pointForm ℓ x i p T = (π₀).real (patch (t₀) ℓ 0) * v.localValue x T i p := rfl

theorem pointForm_le (ℓ : ℝ) (x : UnitTorus) (i : Cell n) (p : E₀) (T : K)
    {B : ℝ} (_hb : 0 ≤ B)
    (hs : |(v.kernel T (baseAt x i p)).re| ≤ B/(t₀)^6) :
    |v.pointForm ℓ x i p T| ≤ testCost ℓ * B := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hp := testCost_nn ℓ
  rw [pointForm_apply,localValue,abs_mul,abs_mul,abs_of_nonneg measureReal_nonneg,
    abs_of_nonneg (show 0 ≤ ((t₀)^2)⁻¹ by positivity)]
  refine (mul_le_mul (window_mass (n:=n) ℓ) (mul_le_mul_of_nonneg_left hs (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem pointForm_norm (h : v.old = (t₀)^2) (ℓ : ℝ)
    (x : UnitTorus) (i : Cell n) (p : E₀) :
    ‖v.pointForm ℓ x i p‖ ≤ testCost ℓ * Reading.report_bound.choose := by
  let C := Reading.report_bound.choose
  have hc : 0 ≤ C := Reading.report_bound.choose_spec.1
  have hC := testCost_nn ℓ
  have ht := v.active
  have hu : v.old ≤ 1 := by linarith only [v.spans,v.small]
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hc) ?_
  intro T
  rw [Real.norm_eq_abs,mul_assoc]
  refine v.pointForm_le ℓ x i p T (mul_nonneg hc (norm_nonneg T)) ?_
  refine (Complex.abs_re_le_norm _).trans ?_
  have hb : ‖(((v.old^3:ℝ):ℂ)*v.kernel T (baseAt x i p))‖ ≤ C*v.old*‖T‖ :=
    Reading.report_bound.choose_spec.2 ht hu T _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hb
  refine le_trans (b:=C*‖T‖/v.old^2) ?_ ?_
  · apply le_of_mul_le_mul_left _ (show 0 < v.old^3 by positivity)
    refine hb.trans_eq ?_
    field_simp
    ring
  change _ ≤ C*‖T‖/(t₀)^6
  rw [show (t₀)^6 = v.old^3 by rw [h];ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_of_le_one ht.le hu (by decide))

end Critical.Tangent.FreeSum.View
