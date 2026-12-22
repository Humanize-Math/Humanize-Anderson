import Critical.TangentSlotNearShade
import Critical.TangentSlotNearArc

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance nearStationInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance nearStationVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "Ends" => UnitTorus × UnitTorus
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
variable {t : ℝ} (ht : 0 < t) (T : Op) (a b : Fn)
variable {r κ : ℝ}



open Board Tangent
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
  {p : ℕ} {Y L D : ℝ} {M : Z → Op}

/-- Piecewise spatial gains can be integrated without any regularity of
the two selected test preimages in the sample variable. -/
theorem screened_pair (hp : p ≠ 0) (hT : AEStronglyMeasurable M μ) (hy : 0 ≤ Y)
    (x y : UnitTorus) (hb : ∀ u, Capped μ (2*p) (fun z =>
      (shade (radial x r κ) (radial y r κ) u : ℂ)*Reading.report ht (M z) u) Y)
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hL : 0 ≤ L) (hD : 0 ≤ D)
    {F G : Z → H}
    (hF : ∀ᵐ z ∂μ, LocalLeg (warm_pos ht) (F z) x r κ L)
    (hG : ∀ᵐ z ∂μ, LocalLeg (warm_pos ht) (G z) y r κ D) :
    Capped μ (2*p) (fun z => ((t^3:ℝ):ℂ)*⟪F z,M z (G z)⟫_ℂ)
      ((L*D)*(radialCost (half_pos hκ) * r^4*Y)) := by
  let T' := hT.mk M
  have he : T' =ᵐ[μ] M := hT.ae_eq_mk.symm
  have hc := pow_nonneg ht.le 3
  refine shaded_pair (warm_pos ht) hp hT.stronglyMeasurable_mk hc hy x y ?_
    hκ hr hu hL hD ?_
  · intro u
    let B := shade (radial x r κ) (radial y r κ) u
    have hu' : Continuous (fun V : Op =>
        B*(t^3*‖physicalHeatSmoothedKernel (warm_pos ht) V u‖)) :=
      continuous_const.mul (continuous_const.mul
        (continuous_const.inner (continuous_id.clm_apply continuous_const)).norm)
    refine ((hb u).major ?_).bound
      (hu'.comp_stronglyMeasurable hT.stronglyMeasurable_mk).aestronglyMeasurable
    filter_upwards [he] with z hz
    change ‖B*(t^3*‖physicalHeatSmoothedKernel (warm_pos ht) (T' z) u‖)‖ ≤
      ‖(B:ℂ)*Reading.report ht (M z) u‖
    rw [hz,Real.norm_of_nonneg (mul_nonneg (shade_pos _ _ _).le (mul_nonneg hc (norm_nonneg _))),
      Reading.report,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ B from (shade_pos _ _ _).le),Real.norm_of_nonneg hc]
  filter_upwards [he,hF,hG] with z hz hf hg
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  refine ⟨f,g,hf,hg,?_⟩
  dsimp only
  change _ ≤ t^3 * ‖⟪_,T' z _⟫_ℂ‖
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,hz,hf',hg']

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal
