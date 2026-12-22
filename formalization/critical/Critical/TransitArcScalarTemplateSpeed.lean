import Critical.TransitArcScalarProducts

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

def hkSum (s : ℝ) (k : I) := 2*main s 0 + 4*main s k

def hkMark (s : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  let J := metricSymbol L k
  let K := cutoffGreenSymbol s (massiveFrequency 1 k)
  let m := main s k
  (-(2*J*m*(2*s+4*K)+2*J*K*(4*s+4*m)+8*J*K*m))

theorem green_speed {p : ℝ} (hp : 0 < p) (t : ℝ) :
    HasDerivAt (fun z => cutoffGreenSymbol (radiusTime z) p)
      (2*radiusTime t*freeHeatSymbol (radiusTime t) p) t := by
  convert (((radius_deriv t).neg.mul_const p).exp.const_sub 1).div_const p using 1
  unfold freeHeatSymbol
  field_simp
  ring

theorem kernel_speed (k : I) (t : ℝ) :
    HasDerivAt (fun z => kernelSum (radiusTime z) k) (hkSum (radiusTime t) k) t := by
  unfold hkSum main
  rw [show massiveFrequency 1 (0:I) = 1 by
    change 1 + frequency (0:I) = 1
    simp [frequency,squareSum,periodicFrequency,gridPoint]]
  exact ((green_speed zero_lt_one t).const_mul 2).add
    ((green_speed (massiveFrequency_pos zero_lt_one k) t).const_mul 4)

theorem insertion_speed (L : Coordinates.Kinetic) (k : I) (t : ℝ) :
    HasDerivAt (fun z => insertedSum (radiusTime z) L k) (hkMark (radiusTime t) L k) t := by
  have he := green_speed (massiveFrequency_pos zero_lt_one k) t
  let J := metricSymbol L k
  convert (((he.const_mul (2*J)).mul (((radius_deriv t).const_mul 2).add
    (he.const_mul 4))).add ((he.pow 2).const_mul (4*J))).neg using 1
  unfold hkMark J main
  norm_num
  ring

def plainSlope (s b β : ℝ) (k : I) := 2*b*β*kernelSum s k + b^2 * hkSum s k

def markedSlope (s b v β ν : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  (2*β*v+2*b*ν)*kernelSum s k + 2*b*v*hkSum s k +
    (2*b*β*insertedSum s L k + b^2 * hkMark s L k)

theorem template_speed (hb : HasDerivAt B β t) (k : I) :
    HasDerivAt (fun z => template (B z) (radiusTime z) k)
      (plainSlope (radiusTime t) (B t) β k) t := by
  convert (hb.pow 2).mul (kernel_speed k t) using 1
  unfold plainSlope
  norm_num

theorem templateMark_speed (hb : HasDerivAt B β t) (hv : HasDerivAt V₀ ν t)
    (L : Coordinates.Kinetic) (k : I) :
    HasDerivAt (fun z => templateMark (B z) (V₀ z) (radiusTime z) L k)
      (markedSlope (radiusTime t) (B t) (V₀ t) β ν L k) t := by
  convert (((hb.const_mul 2).mul hv).mul (kernel_speed k t)).add
    ((hb.pow 2).mul (insertion_speed L k t)) using 1
  unfold markedSlope
  norm_num

end Critical.Tangent.Cubic.Feed.Scalar
