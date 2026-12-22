import Critical.TransitArcLegBox
import Critical.TransitArcLegAction

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegSiteSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegSiteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegSiteProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Q : Ω → Op}
local notation "μ₀" => (P : Measure Ω)

variable {i j : Fin b.n} {hr : 0 < r}

theorem slice_padded (b : Seed.Cover w) (i j : Fin b.n) (hw : 0 < w) (hr : 0 < r)
    (M : Op) :
    ‖slice b i (padded hr M (slice b j unitVector))‖ ≤
      16*w^2*Real.sqrt (kernelPower (b.center i) (b.center j) w hr M) := by
  refine (slice_ball b i _).trans ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  have he : 0 ≤ kernelPower (b.center i) (b.center j) w hr M :=
    integral_nonneg fun _ => sq_nonneg _
  rw [mul_pow,Real.sq_sqrt he,mul_comm]
  exact (kernel_ball hr M (slice_inside b j unitVector) (b.center i)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (slice_unit b j hw) 2) he)

theorem KernelMoments.slice_bound
    (h : KernelMoments P hr Q (b.center i) (b.center j) w 4 A)
    (hw : 0 < w) (ha : 0 ≤ A) {Y : Ω → E₀}
    (hy : Measurable Y) (he : ∀ᵐ z ∂μ₀, Y z = slice b i (padded hr (Q z) (slice b j unitVector))) :
    Bound μ₀ 4 Y (16*w^2*((4*w)^4*A)) := by
  refine (h.fourth hw ha).weighted (by positivity) hy.aestronglyMeasurable ?_
  filter_upwards [he] with z hz
  rw [hz,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact slice_padded b i j hw hr (Q z)

end Critical.LinearFlow.Meter
