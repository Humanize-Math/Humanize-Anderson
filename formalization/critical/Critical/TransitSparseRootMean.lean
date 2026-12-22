import Critical.TransitSparseLocal
import Critical.TangentFlowSensorLocal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseRootMeanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse
open ShortTest.ShortAt
open scoped ENNReal
local notation "μ" => (volume : Measure UnitTorus)

def rms (E : Set UnitTorus) (F : UnitTorus → ℝ) :=
  (Real.sqrt ((μ).real E))⁻¹ * Real.sqrt (∫ u in E, (F u)^2 ∂μ)

theorem rms_nn (E : Set UnitTorus) (F : UnitTorus → ℝ) : 0 ≤ rms E F := by
  unfold rms
  positivity

theorem rms_identity (E : Set UnitTorus) (F : UnitTorus → ℝ) :
    Real.sqrt ((μ).real E)*rms E F = Real.sqrt (∫ u in E, (F u)^2 ∂μ) := by
  by_cases hz : (μ).real E = 0
  · have hh : (μ) E = 0 := (measureReal_eq_zero_iff (measure_ne_top (μ) E)).mp hz
    rw [hz,Real.sqrt_zero,zero_mul,Measure.restrict_eq_zero.mpr hh,integral_zero_measure,Real.sqrt_zero]
  have hp := Real.sqrt_pos.mpr (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))
  rw [rms,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

theorem rms_le {K : ℝ} (E : Set UnitTorus) {F : UnitTorus → ℝ}
    (hp : ∀ u, 0 ≤ F u) (hb : ∀ u, F u ≤ K) :
    rms E F ≤ K := by
  have hk := (hp 0).trans (hb 0)
  have he : 0 ≤ (μ).real E := measureReal_nonneg
  have hi : ∫ u in E, (F u)^2 ∂μ ≤ (μ).real E*K^2 := by
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_const (K^2)) (ae_of_all _ fun u => pow_le_pow_left₀ (hp u) (hb u) 2)) ?_
    rw [setIntegral_const,smul_eq_mul]
  have hh := Real.sqrt_le_sqrt hi
  rw [Real.sqrt_mul he,Real.sqrt_sq hk,← rms_identity] at hh
  rcases eq_or_lt_of_le he with h|h
  · rw [rms,← h,Real.sqrt_zero,inv_zero,zero_mul]; exact hk
  exact le_of_mul_le_mul_left hh (Real.sqrt_pos.mpr h)

theorem projected_norm {E : Set UnitTorus} (hE : MeasurableSet E) (f : UnitTorusL2)
    {F : UnitTorus → ℝ} (hm : Measurable F) (hp : ∀ u, 0 ≤ F u)
    (hb : ∃ K : ℝ, ∀ u, F u ≤ K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ u ∂(μ).restrict E, ‖f u‖ ≤ c*F u) :
    ‖cellProject E hE f‖ ≤ c*Real.sqrt ((μ).real E)*rms E F := by
  obtain ⟨K,hK⟩ := hb
  have hi : IntegrableOn (fun u => (F u)^2) E (μ) :=
    (integrable_const (K^2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (.of_forall fun u => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (hp u) (hK u) 2))
  have he : 0 ≤ ∫ u in E, (F u)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [mul_assoc,rms_identity]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt he,← integral_const_mul,← integral_indicator hE]
  let g := cellProject E hE f
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner g g)]
  refine integral_mono_ae (L2.integrable_inner g g).re
    ((integrable_indicator_iff hE).mpr (hi.const_mul (c^2))) ?_
  filter_upwards [cellProject_ae E hE f,(ae_restrict_iff' hE).mp h] with u hu hx
  rw [← norm_sq_eq_re_inner,hu]
  by_cases he : u ∈ E
  · rw [indicator_of_mem he,indicator_of_mem he,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx he) 2
  simp [he]

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
