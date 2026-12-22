import PaperAlignment.PowerLensBeam
import Critical.AnnulusFreeReality
noncomputable section
namespace Critical.Tangent.FreeSum
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensQuadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option Elab.async false

open Metric Seed Modes
local instance lensQuadVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

namespace Lens
variable {n : ℕ} {N θ : ℝ} {v : View n N θ} (ℒ : Lens v)
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "t₀" => 1/(n:ℝ)
local notation "S" => UnitTorus × UnitTorus
local notation "K" => UnitTorusOperator


open View (baseAt localValue cellMean)

def window (x : S) (u : S) :=
  conj (ℒ.profile x.1 u.1) *
    ℒ.profile x.2 u.2

def glimpse (y : S) (T : K) (u : S) :=
  (v.w^2)⁻¹ * (ℒ.window y u).re * (v.kernel T u).re

def displacementError (x : α) (y : S) (T : K) (i : Cell n) (u : S) :=
  (ℒ.shifted x y u i - ℒ.coeff x y i) * v.localValue x T i u

def change (ℓ : ℝ) (x : α) (y : S) (T : K) :=
  ∫ u in patch (t₀) ℓ 0, ∑ i, ℒ.displacementError x y T i u ∂π₀

theorem window_cont (y : S) : Continuous (ℒ.window y) := by
  exact (Complex.continuous_conj.comp
    ((ℒ.profile_cont y.1).comp
      continuous_fst)).mul ((ℒ.profile_cont
        y.2).comp continuous_snd)

theorem glimpse_cont (y : S) (T : K) : Continuous (ℒ.glimpse y T) :=
  (continuous_const.mul (Complex.continuous_re.comp (ℒ.window_cont y))).mul
    (Complex.continuous_re.comp (v.kernel_cont T))

theorem shifted_value (x : α) (y : S) (i : Cell n) (u : S) :
    ℒ.shifted x y u i = (t₀)^2/v.w^2 * (ℒ.window y (baseAt x i u)).re := by
  have hh (z : α) : tile (x+z) i = z + tile x i := by unfold tile; abel
  simp only [shifted,Weight.pair,Weight.entry,window,baseAt,beam,Prod.fst_add,Prod.snd_add,hh]

variable [NeZero n]

theorem local_formula (x : α) (y : S) (T : K) (i : Cell n) (u : S) :
    ℒ.glimpse y T (baseAt x i u) = ℒ.coeff x y i * v.localValue x T i u +
      ℒ.displacementError x y T i u := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [displacementError,shifted_value,← add_mul,add_sub_cancel]
  unfold localValue glimpse
  generalize he : (1/(n:ℝ))^2 = a
  have ha : a ≠ 0 := by rw [← he]; positivity
  rw [← mul_one ((v.w^2)⁻¹ * (ℒ.window y (baseAt x i u)).re * (v.kernel T (baseAt x i u)).re),
    ← mul_inv_cancel₀ ha]
  ring

theorem distortion_cont (x : α) (y : S) (T : K) (i : Cell n) :
    Continuous (ℒ.displacementError x y T i) := by
  have he : ℒ.displacementError x y T i = fun u => ℒ.glimpse y T (baseAt x i u) -
      ℒ.coeff x y i * v.localValue x T i u := by
    funext u
    rw [local_formula,add_sub_cancel_left]
  rw [he]
  exact ((ℒ.glimpse_cont y T).comp (continuous_id.add continuous_const)).sub
    (continuous_const.mul (v.localValue_cont x T i))

theorem core_formula (ℓ : ℝ) (x : α) (y : S) (T : K) :
    (∫ u in core (t₀) ℓ, ℒ.glimpse y T u ∂π₀) =
      (∑ i, ℒ.coeff x y i * v.cellMean ℓ x T i) + ℒ.change ℓ x y T := by
  have hi (i : Cell n) : IntegrableOn (ℒ.displacementError x y T i)
      (patch (t₀) ℓ 0) (π₀) :=
    (ℒ.distortion_cont x y T i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← tiles_exact ℓ (n:=n) x ((ℒ.glimpse_cont y T).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),change,integral_finset_sum _ (fun i _ => hi i),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [moved_cell,cellMean,← integral_const_mul,← integral_add
    (((v.localValue_cont x T i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _) (hi i)]
  exact integral_congr_ae (.of_forall fun u => ℒ.local_formula x y T i u)
end Lens
end Critical.Tangent.FreeSum
end
