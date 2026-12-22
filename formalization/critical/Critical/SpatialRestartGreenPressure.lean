import Critical.SpatialRestartGreenRms
import Critical.SpatialRestartGreenEnergy
import Critical.SpatialRestartGreenCompare
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenPressureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Alarm.OffBall.Source Tangent.Even
open Spatial (shortCost shortCost_pos)
variable {μ : Measure Y} [IsFiniteMeasure μ] {w : ℝ} {p : ℕ}

theorem pressure_meas (b : Contact Y β) (x : UnitTorus) (r κ : ℝ) :
    Measurable fun z => pressure b z x r κ :=
  (measured (Shot.warm_pos b.positive) b.field_meas 0 (Decay.radial x r κ)).const_mul _

def cold (b : Contact Y β) : 0 < b.S/32 := by have := b.positive; positivity

theorem pressure_bound (b : Contact Y β) (hw : 0 < w) (hb : b.S = w^2) (x : UnitTorus)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < κ)
    {k : ℝ} (hg : Decay.Gauge (Decay.radial x r κ) k)
    (hk' : b.S/32*(4*k)^2 ≤ 1)
    (hC : 0 ≤ C) (hc : Arc.Convolution w C)
    (hp : p ≠ 0) (hD : 0 ≤ D)
    (hv : ∀ q : PT, Bound μ (2*p) (fun z => physicalHeatSmoothedKernel (cold b) (b.field z) q)
      (Arc.weight w q.1 q.2 * (D/w^6))) :
    Bound μ (2*p) (fun z => pressure b z x r κ)
      ((shortCost * Real.sqrt (C*radialCost hk)) * (r^2/b.S)*D) := by
  let ψ := Decay.radial x r κ
  have hh := rms hw ψ (cold b) hp b.field_meas hD hv
  have H := b.positive
  have hj := shortCost_pos
  refine Bound.mono (hh.weighted (by positivity : 0 ≤ b.S*shortCost)
    (pressure_meas b x r κ).aestronglyMeasurable ?_) ?_
  · filter_upwards with z
    have hc' : Shot.Thermal.energy (Shot.warm_pos b.positive) (b.field z) 0 ψ ≤
        shortCost^2 * Shot.Thermal.energy (cold b) (b.field z) 0 ψ := by
      convert energy_half (cold b) (b.field z) hg hk' using 2
      ring
    have ht := Real.sqrt_le_sqrt hc'
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq shortCost_pos.le] at ht
    unfold pressure
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_assoc]
    exact mul_le_mul_of_nonneg_left ht H.le
  · have hm := Real.sqrt_le_sqrt ((weighted_mass hw ψ hc).trans
      (mul_le_mul_of_nonneg_left (radial_mass hk hr hu x) (by positivity)))
    rw [show C*w^4*(radialCost hk*r^4) = (C*radialCost hk)*(w^2*r^2)^2 by ring,
      Real.sqrt_mul (mul_nonneg hC (radialCost_nn hk)),Real.sqrt_sq (by positivity)] at hm
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ D/w^6))
      (show 0 ≤ b.S*shortCost by positivity)).trans_eq ?_
    rw [hb]
    field_simp
    ring

end Critical.Shield.Method.Vary.Gauge.Board.Green
