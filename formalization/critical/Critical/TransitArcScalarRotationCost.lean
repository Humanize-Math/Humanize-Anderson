import Critical.TransitArcScalarThirdCap
import Critical.TransitArcScalarDefect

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


theorem rotation_price {F : I → I → I → ℂ} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ k, ‖F 0 0 k‖ ≤ D*weight (radiusTime t) k) (a : RealAxis.HeatSymbol) :
    ‖rotation a t F 0 0‖ ≤ 256*Stay.traceMass*D := by
  let f := fun k => coeff a t k * wheel F 0 0 k
  let w := fun k => ‖coeff a t k‖ * weight (radiusTime t) k
  have he (k : I) : ‖f k‖ ≤ w k*(2*D) := by
    rw [show f k = coeff a t k * (F 0 0 k+F 0 0 k) from rfl,norm_mul]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h k) (h k)))
      (norm_nonneg _)).trans_eq ?_
    unfold w
    ring
  have hw : Summable w ∧ ∑' k, w k ≤ 128*Stay.traceMass := connector_trace a t
  have hz : Summable (fun k => w k*(2*D)) := hw.1.mul_right _
  have hf := Summable.of_norm_bounded _ hz he
  refine (norm_tsum_le_tsum_norm hf.norm).trans ((hf.norm.tsum_le_tsum he hz).trans ?_)
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right hw.2 (by positivity : 0 ≤ 2*D)).trans_eq (by ring)

theorem ThirdCap.rotations (hn : Wide N) (hs : 0 < σ)
    (h : ThirdCap μ V N σ r t) (a : RealAxis.HeatSymbol) :
    |(rotation a t (triangle μ V) 0 0).re| ≤ cornerCost N r t 92 ∧
    |(rotation a t (variation μ V) 0 0).re/σ| ≤ cornerCost N r t 18 := by
  constructor
  · exact (Complex.abs_re_le_norm _).trans ((rotation_price (F:=triangle μ V)
      (corner_pos hn r t 96).le (fun k => (h k).1) a).trans
      (corner_absorb hn (by decide) hn.2.2))
  rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
  refine (Complex.abs_re_le_norm _).trans ((rotation_price (F:=variation μ V)
    (mul_nonneg hs.le (corner_pos hn r t 36).le) (fun k => (h k).2.2) a).trans ?_)
  rw [mul_comm σ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (corner_absorb hn (by decide) hn.2.2) hs.le

end Critical.Tangent.Cubic.Feed.Scalar
