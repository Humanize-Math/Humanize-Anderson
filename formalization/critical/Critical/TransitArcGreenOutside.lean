import Critical.TransitArcGreenQuiet
import Critical.TangentStartTape
import Critical.CollarAnnulus
import Critical.TransitHeatSupport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenOutsideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room


set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ}


variable (h : s.Room w)
open Critical.Collar
open Metric
local notation "UV" => UnitTorusL2
local notation "Dom" => UnitTorusDomain
variable {x : UnitTorus} {R r ρ : ℝ} {f : UV}

private theorem cut_exterior {t σ : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (hf : ∀ᵐ z ∂(volume : Measure UnitTorus), dist z x ≤ R → f z = 0)
    (hh : r+Real.sqrt t/10 ≤ R) :
    ∀ᵐ y ∂(volume : Measure UnitTorus), dist y x ≤ r →
      Screen.CutHeat.operator hσ (χ_measurable t) (χ_range t) f y = 0 := by
  let hu := torusHeatKernel_bounded (L := 1) hσ
  have he := boundedIntegralKernelOperator_coe
    (Screen.CutHeat.kernel_measurable σ (χ_measurable t)) hu.choose_spec.1
    (fun z => (Screen.CutHeat.kernel_norm_le σ (χ_range t) z).trans (hu.choose_spec.2 z)) f
  unfold Screen.CutHeat.operator
  filter_upwards [he] with y hy
  intro hd
  rw [hy,boundedIntegralKernelFn]
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℂ)) ?_) (integral_zero _ _)
  filter_upwards [hf] with z hz
  rcases le_or_gt (Real.sqrt t/10) (dist y z) with he|he
  · rw [Screen.CutHeat.kernel,χ_outer ht y z he,Complex.ofReal_zero,zero_mul,zero_mul]
  · rw [hz (by linarith only [hd,he,hh,dist_triangle z y x,dist_comm z y]),mul_zero]

theorem update_exterior (s : Gauge W φ m B A) (j : ℕ)
    (Q U : C(UnitTorus,ℝ))
    (hf : ∀ᵐ z ∂(volume : Measure UnitTorus), dist z x ≤ R → f z = 0)
    (hh : r+Real.sqrt (s.grid.t (j+1))/10 ≤ R)
    (hu : ∀ y, r ≤ dist y x → Q y = U y) :
    s.update j Q f = s.update j U f := by
  let t := s.grid.t (j+1)
  have ht := s.grid.pos (j+1)
  have hσ := div_pos ht (sq_pos_of_pos s.rolling_good.2.1.1)
  let Φ := Screen.CutHeat.operator hσ (χ_measurable t) (χ_range t)
  let G (V : C(UnitTorus,ℝ)) : C(UnitTorus,ℂ) :=
    ⟨fun y => (V y:ℂ),Complex.continuous_ofReal.comp V.continuous⟩
  have he : Screen.multiplication Q (Φ f) = Screen.multiplication U (Φ f) := by
    change torusMultiplication (G Q) (Φ f) = torusMultiplication (G U) (Φ f)
    apply Lp.ext
    filter_upwards [cut_exterior hσ ht hf hh,torusMultiplication_coe (G Q) (Φ f),
      torusMultiplication_coe (G U) (Φ f)] with y hy hq hv
    rw [hq,hv]
    rcases le_total r (dist y x) with hm|hm
    · change (Q y:ℂ)*_ = (U y:ℂ)*_
      rw [hu y hm]
    · have h₀ : Φ f y = 0 := hy hm
      rw [h₀,mul_zero,mul_zero]
  change Screen.correction q.setup.M t Φ (Screen.multiplication Q) f =
    Screen.correction q.setup.M t Φ (Screen.multiplication U) f
  simp only [Screen.correction,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,he]

end Room
end Gauge
end Critical.Shield.Method.Vary
