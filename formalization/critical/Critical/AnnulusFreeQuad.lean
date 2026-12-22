import Critical.AnnulusFreeTileIntegral
import Critical.AnnulusFreeSamples

/-! Localized rows with exact endpoint tests. Offset averaging is
performed separately from the index of the centre replacement errors. -/
noncomputable section
namespace Critical.Tangent.FreeSum.View
open MeasureTheory Metric FixedMass RealAxis Filter PAM4D
open scoped ENNReal FixedMass ComplexConjugate
local instance annularQuadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance annularQuadVolume :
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

def kernel (T : K) :=
  physicalHeatSmoothedKernel (show 0 < v.old/16 by linarith only [v.active]) T

def window (x : S) (u : S) :=
  conj (Weight.profile v.positive v.active v.spans v.small v.a x.1 u.1) *
    Weight.profile v.positive v.active v.spans v.small v.a x.2 u.2

def glimpse (y : S) (T : K) (u : S) :=
  (v.w^2)⁻¹ * (v.window y u).re * (v.kernel T u).re

def baseAt (x : α) (i : Cell n) (u : S) : S := u + (tile x i,tile x i)

def localValue (x : α) (T : K) (i : Cell n) (u : S) :=
  ((t₀)^2)⁻¹ * (v.kernel T (baseAt x i u)).re

def cellMean (ℓ : ℝ) (x : α) (T : K) (i : Cell n) :=
  ∫ u in patch (t₀) ℓ 0, v.localValue x T i u ∂π₀

def displacementError (x : α) (y : S) (T : K) (i : Cell n) (u : S) :=
  (v.shifted x y u i - v.coeff x y i) * v.localValue x T i u

def change (ℓ : ℝ) (x : α) (y : S) (T : K) :=
  ∫ u in patch (t₀) ℓ 0, ∑ i, v.displacementError x y T i u ∂π₀

theorem window_cont (y : S) : Continuous (v.window y) := by
  exact (Complex.continuous_conj.comp
    ((Weight.profile_cont v.positive v.active v.spans v.small v.a y.1).comp
      continuous_fst)).mul ((Weight.profile_cont v.positive v.active v.spans v.small v.a
        y.2).comp continuous_snd)

theorem kernel_cont (T : K) : Continuous (v.kernel T) :=
  continuous_physicalHeatSmoothedKernel _ _

theorem glimpse_cont (y : S) (T : K) : Continuous (v.glimpse y T) :=
  (continuous_const.mul (Complex.continuous_re.comp (v.window_cont y))).mul
    (Complex.continuous_re.comp (v.kernel_cont T))

theorem localValue_cont (x : α) (T : K) (i : Cell n) :
    Continuous (v.localValue x T i) :=
  continuous_const.mul (Complex.continuous_re.comp
    ((v.kernel_cont T).comp (continuous_id.add continuous_const)))

theorem shifted_value (x : α) (y : S) (i : Cell n) (u : S) :
    v.shifted x y u i = (t₀)^2/v.w^2 * (v.window y (baseAt x i u)).re := by
  have hh (z : α) : tile (x+z) i = z + tile x i := by unfold tile; abel
  simp only [shifted,Weight.pair,Weight.entry,window,baseAt,beam,Prod.fst_add,Prod.snd_add,hh]

variable [NeZero n]

theorem local_formula (x : α) (y : S) (T : K) (i : Cell n) (u : S) :
    v.glimpse y T (baseAt x i u) = v.coeff x y i * v.localValue x T i u +
      v.displacementError x y T i u := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [displacementError,shifted_value,← add_mul,add_sub_cancel]
  unfold localValue glimpse
  generalize he : (1/(n:ℝ))^2 = a
  have ha : a ≠ 0 := by rw [← he]; positivity
  rw [← mul_one ((v.w^2)⁻¹ * (v.window y (baseAt x i u)).re * (v.kernel T (baseAt x i u)).re),
    ← mul_inv_cancel₀ ha]
  ring

theorem distortion_cont (x : α) (y : S) (T : K) (i : Cell n) :
    Continuous (v.displacementError x y T i) := by
  have he : v.displacementError x y T i = fun u => v.glimpse y T (baseAt x i u) -
      v.coeff x y i * v.localValue x T i u := by
    funext u
    rw [local_formula,add_sub_cancel_left]
  rw [he]
  exact ((v.glimpse_cont y T).comp (continuous_id.add continuous_const)).sub
    (continuous_const.mul (v.localValue_cont x T i))

theorem core_formula (ℓ : ℝ) (x : α) (y : S) (T : K) :
    (∫ u in core (t₀) ℓ, v.glimpse y T u ∂π₀) =
      (∑ i, v.coeff x y i * v.cellMean ℓ x T i) + v.change ℓ x y T := by
  have hi (i : Cell n) : IntegrableOn (v.displacementError x y T i)
      (patch (t₀) ℓ 0) (π₀) :=
    (v.distortion_cont x y T i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← tiles_exact ℓ (n:=n) x ((v.glimpse_cont y T).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),change,integral_finset_sum _ (fun i _ => hi i),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [moved_cell,cellMean,← integral_const_mul,← integral_add
    (((v.localValue_cont x T i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _) (hi i)]
  exact integral_congr_ae (.of_forall fun u => v.local_formula x y T i u)

end Critical.Tangent.FreeSum.View
