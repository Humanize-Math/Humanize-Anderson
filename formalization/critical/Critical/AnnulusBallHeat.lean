import Critical.AnnulusBallError
import Critical.AnnulusBallSquare

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallHeatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ) (z : Z)

local instance annulusBallHeatVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "ν₂" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))


open Tangent Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {t R : ℝ} {μ : Measure Z} [IsFiniteMeasure μ] {T : Z → Op}
def cropped (ht : 0 < t) (T : Op) (R : ℝ) (x : UnitTorus) (p : PT) :=
  LocalAverage.cutoff x (2*R) p.1 *
  (LocalAverage.cutoff x (2*R) p.2 * ‖physicalHeatSmoothedKernel ht T p‖)

theorem cropped_le (ht : 0 < t) (T : Op) (R : ℝ) (x : UnitTorus) (p : PT) :
    ‖cropped ht T R x p‖ ≤ ‖physicalHeatSmoothedKernel ht T p‖ := by
  have hc := LocalAverage.cutoff_range x (2*R)
  unfold cropped
  rw [Real.norm_of_nonneg (mul_nonneg (hc _).1 (mul_nonneg (hc _).1 (norm_nonneg _)))]
  exact (mul_le_of_le_one_left (mul_nonneg (hc _).1 (norm_nonneg _)) (hc _).2).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hc _).2)

theorem cropped_formula (ht : 0 < t) (T : Op) (R : ℝ) (x : UnitTorus) :
    localEnergy ht T x R = ∫ p, ‖cropped ht T R x p‖^2 ∂ν₂ := by
  simp only [localEnergy,cropped,Real.norm_eq_abs,sq_abs,mul_pow]

theorem cropped_cont (ht : 0 < t) (R : ℝ) :
    Continuous (fun z : (Op × UnitTorus) × PT => cropped ht z.1.1 R z.1.2 z.2) := by
  have hc : Continuous (fun p : UnitTorus × UnitTorus => LocalAverage.cutoff p.1 (2*R) p.2) :=
    continuous_const.min (continuous_const.max
      ((continuous_const.sub (continuous_snd.dist continuous_fst)).div_const _))
  have hh : Continuous (physicalHeatVector (L:=1) ht) := continuous_physicalHeatVector _
  refine (hc.comp (continuous_fst.snd.prodMk continuous_snd.fst)).mul
    ((hc.comp (continuous_fst.snd.prodMk continuous_snd.snd)).mul ?_)
  exact ((hh.comp continuous_snd.fst).inner
    (continuous_fst.fst.clm_apply (hh.comp continuous_snd.snd))).norm

theorem window_cont (ht : 0 < t) (T : Op) (R : ℝ) :
    Continuous (fun x => localEnergy ht T x R) := by
  simp only [cropped_formula]
  have hc : Continuous (fun z : UnitTorus × PT => ‖cropped ht T R z.1 z.2‖^2) :=
    ((cropped_cont ht R).comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).norm.pow _
  simpa only [setIntegral_univ] using
    continuous_parametric_integral_of_continuous (μ:=ν₂) hc isCompact_univ

theorem window_measured (ht : 0 < t) (hT : StronglyMeasurable T) (R : ℝ) :
    Measurable (fun z : Z × UnitTorus => localEnergy ht (T z.1) z.2 R) := by
  simp only [cropped_formula]
  have ht' : StronglyMeasurable
      (fun z : (Z × UnitTorus) × PT => ((T z.1.1,z.1.2),z.2)) :=
    ((hT.comp_measurable measurable_fst.fst).prodMk
      measurable_fst.snd.stronglyMeasurable).prodMk measurable_snd.stronglyMeasurable
  exact (((cropped_cont ht R).comp_stronglyMeasurable ht').norm.pow 2).integral_prod_right'.measurable

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary

