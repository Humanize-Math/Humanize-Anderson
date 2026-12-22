import PaperAlignment.SecantFrame

import Critical.FastClampMesh

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Meter.Trace.Growth
local notation "I₀" => continuum

theorem net_sqrt (hn : 0 < N) :
    net (1/100) (Real.sqrt N)/N = 101*N^(-(1:ℝ)) + N^(-(1/2:ℝ)) := by
  rw [net,abs_of_nonneg (Real.sqrt_nonneg _),add_div,Real.rpow_neg_one,Real.sqrt_eq_rpow,
    div_eq_mul_inv _ N,div_eq_mul_inv (N^(1/2:ℝ)) N,←Real.rpow_neg_one N,←Real.rpow_add hn]
  norm_num

theorem chord_fine (K A : ℝ) (hd : 0 < δ) (hu : δ < 1/2) :
    ∀ᶠ N in atTop, ReadyMesh (1/100) (Real.sqrt N) K A N δ := by
  have hc := Meter.Trace.continuum_pos
  have he : Tendsto (fun n : ℝ => K^2*n^(-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hd).const_mul (K^2)
  have ht (a : ℝ) (ha : a < 1/2) :
      Tendsto (fun n : ℝ => (net (1/100) (Real.sqrt n)/n)*n^a) atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_neg_atTop (show 0 < 1-a by linarith only [ha])).const_mul 101).add
      (tendsto_rpow_neg_atTop (sub_pos.mpr ha))
    rw [mul_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
    rw [net_sqrt hn,add_mul,mul_assoc,←Real.rpow_add hn,←Real.rpow_add hn]
    simp only [neg_sub]
    ring_nf
  have hv : Tendsto (fun n : ℝ => net (1/100) (Real.sqrt n)/n) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero,mul_one] using ht 0 (by norm_num)
  have hh (C : ℝ) : Tendsto (fun n : ℝ => C*(net (1/100) (Real.sqrt n)/n)) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hv.const_mul C
  have hp := (ht δ hu).const_mul (Meter.Trace.Growth.loss A K)
  rw [mul_zero] at hp
  filter_upwards [eventually_ge_atTop (400:ℝ),hv.eventually (gt_mem_nhds zero_lt_one),
    hp.eventually (gt_mem_nhds zero_lt_one),he.eventually (gt_mem_nhds (by norm_num :
    (0:ℝ)<1/2)),eventually_ge_atTop (K^2),
    (hh (Meter.Trace.wireCost none)).eventually (gt_mem_nhds (by positivity : 0 < 8*I₀)),
    (hh A).eventually (gt_mem_nhds (by positivity : 0 < 4*I₀))] with N hn hn' hN h₁ h₂ h₃ h₄
  have hn₀ : 0 < N := by linarith only [hn]
  refine ⟨⟨hn₀,by linarith only [hn],by linarith only [hn],hn'.le,?_⟩,h₁.le,h₂,h₃.le,h₄.le⟩
  rw [Real.rpow_neg hn₀.le,←one_div,le_div_iff₀ (by positivity : 0 < N^δ),mul_assoc]
  exact hN.le

end Gauge
end Critical.Shield.Method.Vary
