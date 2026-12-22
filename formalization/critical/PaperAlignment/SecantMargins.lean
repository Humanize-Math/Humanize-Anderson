import PaperAlignment.SecantGeometry
import PaperAlignment.CommonSegmentCumulants

import Critical.FastClampMesh

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantMarginsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


open Meter.Trace.Growth
local notation "I₀" => continuum

structure ArcMargins (D K N δ ξ : ℝ) : Prop where
  lower : (2*D)*N^(-δ) ≤ 1/D
  width : 1025*K ≤ D*N^ξ
  small : 1/Real.sqrt N + K*N^(-δ) + (2*D)*N^(-δ) ≤ Meter.radius

theorem arc_margins (hd : 0 < D₀) (K : ℝ) (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∀ᶠ N in atTop, ArcMargins D₀ K N δ ξ := by
  have ha := tendsto_rpow_neg_atTop hδ
  have h₁ : Tendsto (fun n : ℝ => (2*D₀)*n^(-δ)) atTop (𝓝 0) := by
    simpa using ha.const_mul (2*D₀)
  have h₂ : Tendsto (fun n : ℝ => 1/Real.sqrt n + K*n^(-δ) + (2*D₀)*n^(-δ))
      atTop (𝓝 0) := by
    have hh : Tendsto (fun s : ℝ => 1/Real.sqrt s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop.2 (fun x =>
        (eventually_ge_atTop (x^2)).mono (fun _ hx => Real.le_sqrt_of_sq_le hx)))
    simpa only [mul_zero,add_zero] using (hh.add (ha.const_mul K)).add h₁
  filter_upwards [h₁.eventually (gt_mem_nhds (one_div_pos.mpr hd)),
    (tendsto_rpow_atTop hξ).eventually (eventually_ge_atTop (1025*K/D₀)),
    h₂.eventually (gt_mem_nhds Meter.radius_pos)] with N h₁ h₂ h₃
  exact ⟨h₁.le,(div_le_iff₀' hd).mp h₂,h₃.le⟩

theorem arc_displacement {a : Coordinates.Kinetic}
    (hn : 1 ≤ N) (hd : 0 < D₀) (hξ : ξ+δ ≤ ε) (ha : ‖m₀-a‖ ≤ 2*N^(-ε)) :
    Meter.firstCost D₀ N ξ (a-m₀) ≤ (2*D₀)*N^(-δ) := by
  have hp := zero_lt_one.trans_le hn
  rw [Meter.firstCost,norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ D₀*N^ξ)).trans ?_
  rw [show D₀*N^ξ*(2*N^(-ε)) = (2*D₀)*(N^ξ*N^(-ε)) by ring,← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
    (by linarith only [hξ])) (by positivity)

end Gauge
end Critical.Shield.Method.Vary
