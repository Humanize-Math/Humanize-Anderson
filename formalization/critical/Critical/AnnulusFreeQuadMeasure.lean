import Critical.AnnulusFreeQuad

/-! Localized rows with exact endpoint tests. Offset averaging is
performed separately from the index of the centre replacement errors. -/
noncomputable section
namespace Critical.Tangent.FreeSum.View
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped InnerProductSpace ENNReal FixedMass ComplexConjugate
local instance annularBeamFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance annularBeamVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {n : ℕ} {N θ : ℝ} (v : View n N θ)
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "t₀" => 1/(n:ℝ)
local notation "S" => UnitTorus × UnitTorus
local notation "K" => UnitTorusOperator

def touch (y : S) : K →L[ℝ] ℂ :=
  let H := torusFourierHeat (v.old/16) (by linarith only [v.active])
  let f := fun u => H (Weight.outgoing v.active v.spans v.small v.a u)
  (((((v.w^2:ℝ):ℂ)⁻¹) • (innerSL ℂ (f y.1)).comp
      (ContinuousLinearMap.apply ℂ UnitTorusL2 (f y.2))).restrictScalars ℝ)

def intensity (y : S) (T : K) (u : S) :=
  ((v.w^2:ℝ):ℂ)⁻¹*(v.window y u * v.kernel T u)

def distant (ℓ : ℝ) (y : S) (T : K) :=
  ∫ u in (core (t₀) ℓ)ᶜ, v.intensity y T u ∂π₀

def imagpart (ℓ : ℝ) (y : S) (T : K) :=
  ∫ u in core (t₀) ℓ, v.intensity y T u - (v.glimpse y T u : ℂ) ∂π₀

theorem touch_test (y : S) (T : K) :
    v.touch y T =
      ((v.w^2:ℝ):ℂ)⁻¹ * Weight.test v.positive v.active v.spans v.small v.a T y := by
  rw [Weight.test_eq]
  rfl

theorem touch_integral (y : S) (T : K) :
    v.touch y T = ∫ u, v.intensity y T u ∂π₀ := by
  rw [v.touch_test,Weight.test,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold intensity window kernel
  ring

theorem intensity_cont (y : S) (T : K) : Continuous (v.intensity y T) :=
  continuous_const.mul ((v.window_cont y).mul (v.kernel_cont T))

theorem vanish (ℓ : ℝ) (y : S) (T : K)
    (hw : ∀ u, (v.window y u).im = 0)
    (hk : ∀ u, (v.kernel T u).im = 0) : v.imagpart ℓ y T = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u _
  apply sub_eq_zero.mpr
  rw [intensity,glimpse,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_inv]
  rw [show ((v.window y u).re:ℂ) = v.window y u by apply Complex.ext <;> simp [hw],
      show ((v.kernel T u).re:ℂ) = v.kernel T u by apply Complex.ext <;> simp [hk],mul_assoc]

variable [NeZero n]

theorem decomposition (ℓ : ℝ) (x : α) (y : S) (T : K) :
    v.touch y T = (((∑ i, v.coeff x y i * v.cellMean ℓ x T i)
      + v.change ℓ x y T:ℝ):ℂ) + v.imagpart ℓ y T + v.distant ℓ y T := by
  have hi : Integrable (v.intensity y T) (π₀) :=
    (v.intensity_cont y T).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun u => (v.glimpse y T u : ℂ)) (π₀) :=
    (Complex.continuous_ofReal.comp (v.glimpse_cont y T)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [touch_integral,← v.core_formula ℓ x y T,imagpart,distant,
    integral_sub hi.integrableOn hg.integrableOn,integral_complex_ofReal,add_sub_cancel,
    integral_add_compl (core_meas (t₀) ℓ) hi]

end Critical.Tangent.FreeSum.View
