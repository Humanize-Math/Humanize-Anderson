import Critical.SpatialRestartGreenVolume
import Critical.JointCellEntries
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenRmsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod (μ₀) (μ₀))
variable {w : ℝ} (hw : 0 < w) (ψ : Fn)

variable {μ : Measure Y} [IsFiniteMeasure μ] {V : Y → Op} {p : ℕ}

private theorem swap (F : Y → PT → ℂ) (hc : ∀ z, Continuous (F z))
    (hm : ∀ p : PT, Measurable fun z => F z p) :
    Measurable (fun z : Y × PT => F z.1 z.2) := by
  have hh := measurable_uncurry_of_continuous_of_measurable (u:=fun p z => F z p) hc hm
  exact hh.comp (show Measurable (@Prod.swap Y PT) from measurable_swap)

theorem joint (ht : 0 < τ) (hm : ∀ f, Measurable fun z => V z f) :
    Measurable (fun z : Y × PT => physicalHeatSmoothedKernel ht (V z.1) z.2) := by
  apply swap (fun z => physicalHeatSmoothedKernel ht (V z))
  · exact fun z => continuous_physicalHeatSmoothedKernel ht (V z)
  · exact fun x => Arc.meas_kernel hm ht x.1 x.2

theorem measured (ht : 0 < τ) (hm : ∀ f, Measurable fun z => V z f)
    (u v : Fn) :
    Measurable fun z => Real.sqrt (Shot.Thermal.energy ht (V z) u v) := by
  let F : Y × PT → ℝ := fun z =>
    Shot.Thermal.fee u v z.2 * ‖physicalHeatSmoothedKernel ht (V z.1) z.2‖^2
  have hF : Measurable F :=
    ((fee_cont _ _).measurable.comp measurable_snd).mul ((joint ht hm).norm.pow_const 2)
  exact Real.continuous_sqrt.measurable.comp hF.stronglyMeasurable.integral_prod_right'.measurable

include hw in
theorem rms (ht : 0 < τ) (hp : p ≠ 0) (hm : ∀ f, Measurable fun z => V z f) (hD : 0 ≤ D)
    (hv : ∀ q : PT, Bound μ (2*p) (fun z => physicalHeatSmoothedKernel ht (V z) q)
      (Arc.weight w q.1 q.2 * (D/w^6))) :
    Bound μ (2*p) (fun z => Real.sqrt (Shot.Thermal.energy ht (V z) 0 ψ))
      (Real.sqrt ((weightedLaw w ψ).real univ) * (D/w^6)) := by
  let F : Y × PT → ℝ := fun z =>
    (Arc.weight w z.2.1 z.2.2)⁻¹ * ‖physicalHeatSmoothedKernel ht (V z.1) z.2‖
  have hF : Measurable F :=
    (Arc.weight_cont hw).measurable.comp measurable_snd |>.inv.mul (joint ht hm).norm
  have hG (q : PT) : Bound μ (2*p) (fun z => F (z,q)) (D/w^6) := by
    have hu := Arc.weight_pos hw q.1 q.2
    have hb := (hv q).norm.scale (Arc.weight w q.1 q.2)⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hu.le),inv_mul_cancel_left₀ hu.ne'] at hb
    exact hb
  haveI := weighted_finite hw ψ
  have hi := Bound.rms (F:=F) (μ:=μ) (ρ:=weightedLaw w ψ) hp
    (show 0 ≤ D/w^6 by positivity) hF.aestronglyMeasurable hG
  have he (z : Y) : (∫ q, ‖F (z,q)‖^2 ∂weightedLaw w ψ) = Shot.Thermal.energy ht (V z) 0 ψ := by
    rw [weighted_eq hw]
    refine integral_congr_ae (Eventually.of_forall ?_)
    intro q
    have hu := Arc.weight_pos hw q.1 q.2
    dsimp only [density,F]
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hu.le) (norm_nonneg _)),mul_pow,
      inv_pow,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero 2 hu.ne')]
  simp_rw [he] at hi
  exact hi

end Critical.Shield.Method.Vary.Gauge.Board.Green
