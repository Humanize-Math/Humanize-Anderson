import Critical.TransitArcScalarMeanInterior
import Critical.TransitArcScalarTemplateSpeed

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


variable {Q : ℝ → Coordinates.Kinetic} {D : Coordinates.Kinetic}

def modeForm (k : I) : Coordinates.Kinetic →L[ℝ] ℝ :=
  let m : Coordinates.Kinetic →ₗ[ℝ] ℝ :=
    { toFun := fun L => metricSymbol L k
      map_add' := by
        intro X Y
        have h := symbol_difference (X+Y) Y k
        rw [add_sub_cancel_right] at h
        linarith only [h]
      map_smul' := fun c X => symbol_scale X c k }
  m.toContinuousLinearMap

theorem motion_insertion (h : HasDerivAt Q D t) (k : I) :
    HasDerivAt (fun z => insertedSum (radiusTime z) (Q z) k)
      (hkMark (radiusTime t) (Q t) k + insertedSum (radiusTime t) D k) t := by
  have he := green_speed (massiveFrequency_pos zero_lt_one k) t
  have hq : HasDerivAt (fun z => metricSymbol (Q z) k) (metricSymbol D k) t :=
    (modeForm k).hasFDerivAt.comp_hasDerivAt t h
  convert ((((hq.const_mul 2).mul he).mul (((radius_deriv t).const_mul 2).add
    (he.const_mul 4))).add ((hq.const_mul 4).mul (he.pow 2))).neg using 1
  unfold hkMark main insertedSum
  norm_num
  ring

theorem motion_template (hb : HasDerivAt B β t) (hv : HasDerivAt V₀ ν t)
    (h : HasDerivAt Q D t) (k : I) :
    HasDerivAt (fun z => templateMark (B z) (V₀ z) (radiusTime z) (Q z) k)
      (markedSlope (radiusTime t) (B t) (V₀ t) β ν (Q t) k +
        (B t)^2 * insertedSum (radiusTime t) D k) t := by
  convert (((hb.const_mul 2).mul hv).mul (kernel_speed k t)).add
    ((hb.pow 2).mul (motion_insertion h k)) using 1
  unfold markedSlope
  norm_num
  ring

theorem insertion_difference (s : ℝ) (X Y : Coordinates.Kinetic) (k : I) :
    insertedSum s (X-Y) k = insertedSum s X k - insertedSum s Y k := by
  simp only [insertedSum,symbol_difference]
  ring

theorem insertion_motion (hs : 0 < s) (D : Coordinates.Kinetic) (k : I) :
    |insertedSum s D k| ≤ ‖D‖*(64*s) := by
  have hx : ‖‖D‖⁻¹ • D‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖D‖⁻¹)]
    by_cases h : D = 0
    · simp [h]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have he : insertedSum s D k = ‖D‖ * insertedSum s (‖D‖⁻¹ • D) k := by
    have hu : ‖D‖ • (‖D‖⁻¹ • D) = D := by
      by_cases h : D = 0
      · simp [h]
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]
    conv_lhs => rw [← hu]
    simp only [insertedSum,symbol_scale]
    ring
  rw [he,abs_mul,abs_of_nonneg (norm_nonneg D)]
  exact mul_le_mul_of_nonneg_left (insertion_bound hs hx k) (norm_nonneg _)

end Critical.Tangent.Cubic.Feed.Scalar
