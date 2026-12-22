import PaperAlignment.PowerLensQuad
import PaperAlignment.PowerLensPair
noncomputable section
namespace Critical.Tangent.FreeSum
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensTouchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

open Metric Seed Modes
local instance lensTouchVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

namespace Lens
variable {n : ℕ} {N θ : ℝ} {v : View n N θ} (ℒ : Lens v)
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "t₀" => 1/(n:ℝ)
local notation "S" => UnitTorus × UnitTorus
local notation "K" => UnitTorusOperator


open View (kernel)

def touch (y : S) : K →L[ℝ] ℂ :=
  let H := torusFourierHeat (v.old/16) (by linarith only [v.active])
  let f := fun u => H (ℒ.outgoing u)
  (((((v.w^2:ℝ):ℂ)⁻¹) • (innerSL ℂ (f y.1)).comp
      (ContinuousLinearMap.apply ℂ UnitTorusL2 (f y.2))).restrictScalars ℝ)

def intensity (y : S) (T : K) (u : S) :=
  ((v.w^2:ℝ):ℂ)⁻¹*(ℒ.window y u * v.kernel T u)

def distant (ℓ : ℝ) (y : S) (T : K) :=
  ∫ u in (core (t₀) ℓ)ᶜ, ℒ.intensity y T u ∂π₀

def imagpart (ℓ : ℝ) (y : S) (T : K) :=
  ∫ u in core (t₀) ℓ, ℒ.intensity y T u - (ℒ.glimpse y T u : ℂ) ∂π₀

theorem touch_test (y : S) (T : K) :
    ℒ.touch y T =
      let H := torusFourierHeat (L:=1) (v.old/16) (by linarith only [v.active])
      ((v.w^2:ℝ):ℂ)⁻¹ * ⟪H (ℒ.outgoing y.1), T (H (ℒ.outgoing y.2))⟫_ℂ := rfl

theorem touch_integral (y : S) (T : K) :
    ℒ.touch y T = ∫ u, ℒ.intensity y T u ∂π₀ := by
  have he := Weight.heat_test (show 0 < v.old/16 by linarith only [v.active])
    T _ _ _ _ (ℒ.profile_cont y.1) (ℒ.profile_cont y.2)
      (ℒ.profile_ae y.1) (ℒ.profile_ae y.2)
  rw [ℒ.touch_test]
  dsimp only
  rw [← he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold intensity window View.kernel
  ring

theorem intensity_cont (y : S) (T : K) : Continuous (ℒ.intensity y T) :=
  continuous_const.mul ((ℒ.window_cont y).mul (v.kernel_cont T))

theorem vanish (ℓ : ℝ) (y : S) (T : K)
    (hw : ∀ u, (ℒ.window y u).im = 0)
    (hk : ∀ u, (v.kernel T u).im = 0) : ℒ.imagpart ℓ y T = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u _
  apply sub_eq_zero.mpr
  rw [intensity,glimpse,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_inv]
  rw [show ((ℒ.window y u).re:ℂ) = ℒ.window y u by apply Complex.ext <;> simp [hw],
      show ((v.kernel T u).re:ℂ) = v.kernel T u by apply Complex.ext <;> simp [hk],mul_assoc]

variable [NeZero n]

theorem decomposition (ℓ : ℝ) (x : α) (y : S) (T : K) :
    ℒ.touch y T = (((∑ i, ℒ.coeff x y i * v.cellMean ℓ x T i)
      + ℒ.change ℓ x y T:ℝ):ℂ) + ℒ.imagpart ℓ y T + ℒ.distant ℓ y T := by
  have hi : Integrable (ℒ.intensity y T) (π₀) :=
    (ℒ.intensity_cont y T).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun u => (ℒ.glimpse y T u : ℂ)) (π₀) :=
    (Complex.continuous_ofReal.comp (ℒ.glimpse_cont y T)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [touch_integral,← ℒ.core_formula ℓ x y T,imagpart,distant,
    integral_sub hi.integrableOn hg.integrableOn,integral_complex_ofReal,add_sub_cancel,
    integral_add_compl (core_meas (t₀) ℓ) hi]



omit [NeZero n] in
theorem no_imaginary
    (he : ∀ k, v.a.ω (-k) = v.a.ω k) (ℓ : ℝ) (y : UnitTorus × UnitTorus)
    (T : UnitTorusOperator) (hT : PreservesReal T) : ℒ.imagpart ℓ y T = 0 := by
  apply ℒ.vanish
  · intro u
    have hc : conj (ℒ.window y u) = ℒ.window y u := by
      rw [window,map_mul,Complex.conj_conj,ℒ.profile_real he,
        ℒ.profile_real he]
    have hi := congrArg Complex.im hc
    rw [Complex.conj_im] at hi
    linarith
  · intro u
    have hf : ((v.kernel T u).re:ℂ) = v.kernel T u :=
      physicalHeatSmoothedKernel_real_of_conjugation _ T hT u.1 u.2
    exact (congrArg Complex.im hf).symm


end Lens
end Critical.Tangent.FreeSum
end
