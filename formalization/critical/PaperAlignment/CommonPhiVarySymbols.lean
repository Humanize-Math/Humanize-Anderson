import PaperAlignment.CommonPhiVaryBounds

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVarySymbolsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ


open RealAxis.HeatSymbol Method.Vary.Lens
namespace PhiPlane
variable {H : ℕ → KineticMatrix} {hH : ∀ n, matrixCube (H n) (1/8)} (hm : Approaching H Gₐ)
local notation "αₙ" => fun n => matrixHeat (H n) (hH n)
local notation "α₀" => matrixHeat Gₐ hₐ

namespace Approaching
include hm

theorem principal_limit :
    Tendsto (fun n => principal (matrixKinetic (H n) (hH n))) atTop
      (𝓝 (principal (matrixKinetic Gₐ hₐ))) := by
  obtain ⟨e,he,he'⟩ := hm
  have hh : Tendsto (fun n => 4*e n) atTop (𝓝 0) := by simpa only [mul_zero] using he.const_mul 4
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hh)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (he' n).1) ?_
  intro f
  rw [ContinuousLinearMap.sub_apply,principal_apply,principal_apply]
  exact (matrixKinetic_change (hH n) hₐ (he' n).1 (he' n).2 (Lens.lift f)).trans_eq (by rw [Lens.lift_repr])

theorem corr_limit (ht : 0 < t) :
    Tendsto (fun n => Screen.corr (matrixHeat (H n) (hH n)) t) atTop
      (𝓝 (Screen.corr (matrixHeat Gₐ hₐ) t)) := by
  obtain ⟨e,he,he'⟩ := hm
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => Freeze.corr_sharp (hH n) hₐ ht (he' n).1 (he' n).2) ?_)
  simpa only [mul_zero,zero_div] using (he.const_mul 32).div_const t

theorem level_limit (t : ℝ) :
    Tendsto (fun n => (matrixHeat (H n) (hH n)).L t) atTop (𝓝 ((α₀).L t)) := by
  have hh := hm.corr_limit (hH:=hH) (hₐ:=hₐ) (time_pos t)
  simpa only [time,Screen.corr_radius _ (Real.exp_pos _),Real.log_exp,neg_neg] using hh

theorem factor_limit (t : ℝ) :
    Tendsto (fun n => (matrixHeat (H n) (hH n)).F t) atTop (𝓝 ((α₀).F t)) := by
  simp_rw [FixedTrack.double_corr]
  exact (hm.corr_limit (half_pos (time_pos t))).sub (hm.corr_limit (time_pos t))

theorem short_limit (t : ℝ) :
    Tendsto (fun n => (matrixHeat (H n) (hH n)).shortGreen t) atTop (𝓝 ((α₀).shortGreen t)) := by
  obtain ⟨e,he,he'⟩ := hm
  have hh : Tendsto (fun n => 8*e n*time t) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (he.const_mul 8).mul_const (time t)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hh)
  have hc := VaryMatrix.green_le (hH n) hₐ (time_pos t) (he' n).1 (he' n).2
  rw [Alarm.Mass.green,Alarm.Mass.green,time,Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp,neg_neg] at hc
  exact hc

end Approaching

end PhiPlane
end Critical.Shield.Prescribed
