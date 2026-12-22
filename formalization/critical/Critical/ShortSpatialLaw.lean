import Critical.ShortSpatialDecay

/-! The inverse spatial weight and its probability measure are explicit.
The only normalization constant is the integral of the squared profile. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w)
local notation "τ" => (volume : Measure UnitTorus)

def weight₁₀ (w : ℝ) (x : UnitTorus) := decay w 10 0 x / 6

include hw
theorem weight_pos (x : UnitTorus) : 0 < weight₁₀ w x :=
  div_pos (decay_pos hw 10 0 x) (by norm_num)

theorem weight_small (x : UnitTorus) : weight₁₀ w x ≤ 1 :=
  (div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mpr ((decay_le_one hw 10 0 x).trans (by norm_num))

theorem weight_cont : Continuous (weight₁₀ w) := (decay_cont hw 10 0).div_const _

def squareMass (w : ℝ) := ∫ x, weight₁₀ w x ^ 2

theorem weight_int : Integrable (fun x => weight₁₀ w x ^ 2) τ :=
  ((weight_cont hw).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mass_pos : 0 < squareMass w := by
  refine (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) (weight_int hw)).mpr ?_
  have h : Function.support (fun x => weight₁₀ w x^2) = Set.univ :=
    Set.eq_univ_of_forall (fun x => (sq_pos_of_pos (weight_pos hw x)).ne')
  rw [h,measure_univ]
  exact zero_lt_one

theorem mass_small : squareMass w ≤ (w^2)^2 := by
  have he (x : UnitTorus) : weight₁₀ w x ^ 2 = decay w 20 0 x / 36 := by
    simp only [weight₁₀,decay,div_pow,one_pow,← pow_mul]
    norm_num
  rw [squareMass]
  simp_rw [he]
  rw [integral_div]
  refine (div_le_div_of_nonneg_right (decay_mass hw (by decide : 16 ≤ 20) 0)
    (by norm_num : (0:ℝ) ≤ 36)).trans ?_
  nlinarith only [sq_nonneg (w^2)]

theorem weight_l2 : Real.sqrt (∫ x, ‖weight₁₀ w x‖^2) ≤ w^2 := by
  simp_rw [Real.norm_of_nonneg (weight_pos hw _).le]
  exact Real.sqrt_le_iff.mpr ⟨sq_nonneg w,mass_small hw⟩

def spatialPrice (w : ℝ) (x : UnitTorus) := weight₁₀ w x^2 / squareMass w

theorem spatialPrice_pos (x : UnitTorus) : 0 < spatialPrice w x :=
  div_pos (sq_pos_of_pos (weight_pos hw x)) (mass_pos hw)

theorem price_meas : Measurable (spatialPrice w) :=
  (((weight_cont hw).pow 2).div_const _).measurable

def spatialLaw : ProbabilityMeasure UnitTorus := by
  refine ⟨(τ).withDensity (fun x => ENNReal.ofReal (spatialPrice w x)),⟨?_⟩⟩
  have hi : Integrable (spatialPrice w) τ := (weight_int hw).div_const _
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => (spatialPrice_pos hw x).le)]
  simp only [spatialPrice,integral_div]
  change ENNReal.ofReal (squareMass w / squareMass w) = _
  rw [div_self (mass_pos hw).ne',ENNReal.ofReal_one]

theorem spatial_average (F : UnitTorus → ℝ) :
    (∫ x, F x ∂(spatialLaw hw : Measure UnitTorus)) = ∫ x, spatialPrice w x * F x := by
  change (∫ x, F x ∂(τ).withDensity fun x => ENNReal.ofReal (spatialPrice w x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul (price_meas hw).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (spatialPrice_pos hw _).le,smul_eq_mul]

end Critical.ShortTest.ShortAt
