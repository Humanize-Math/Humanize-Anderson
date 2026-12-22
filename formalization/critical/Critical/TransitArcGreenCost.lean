import Critical.TransitArcGreenScale
import Critical.TransitArcGreenCross
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance arcLocalizedDistanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}


open Alarm.OffBall.Source
open Spatial (shortCost shortCost_pos)
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod (μ₀) (μ₀))
local instance arcLocalizedVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {w B : ℝ} (ψ : Fn)

open Shot
open Critical.Collar
variable (b : Contact Y β) {t K : ℝ} {P : Op}
local notation "Dom" => UnitTorusDomain

def ColumnPrice (P : Op) (z : Y) (F D : ℝ) : Prop :=
  ∀ x : UnitTorus, ‖b.b.A z (responseDomain b z x)‖ ≤ D / b.S^2 ∧
    ‖P (b.G z (markedSource b x))‖ ≤ D * (F⁻¹)^12 / b.S

theorem local_difference {z z' : Y} (p : PT)
    (d : Critical.Collar.Geometry (b.b.A z') P t C K)
    (hc : 0 ≤ C) (hp : ‖P‖ ≤ 1) (hk : 0 ≤ K)
    (hg : Positive (Critical.Collar.boost (b.b.A z') t)) (he : d.Same (b.b.A z))
    {F : ℝ} (hF : 0 < F) (hD : 0 ≤ D)
    (ht : (F⁻¹)^20*b.S ≤ t) (ht' : t ≤ (F⁻¹)^12*b.S)
    (ha : ColumnPrice b P z' F D) (hb : ColumnPrice b P z F D) :
    ‖physicalHeatSmoothedKernel (cold b) (b.field z-b.field z') p‖ ≤
      comparisonCost C K D * (F⁻¹)^4 / b.S^3 := by
  obtain ⟨hu₁,hu₂⟩ := ha p.1
  obtain ⟨hv₁,hv₂⟩ := hb p.2
  have ht₀ := lt_of_lt_of_le (mul_pos (pow_pos (inv_pos.mpr hF) 20) b.positive) ht
  exact normalize_comparison (inv_pos.mpr hF) b.positive hc hk hD ht ht'
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hu₁ hv₁ hu₂ hv₂
    (cross_bound b p d ht₀ hc hp hk hg he)

end Critical.Shield.Method.Vary.Gauge.Board.Green
