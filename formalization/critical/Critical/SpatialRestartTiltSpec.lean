import Critical.TransitArcScalarPrincipal
import Critical.SpatialRestartMeanFinal
import Critical.TransitArcScalarThirdTerms

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}


def plainSlice (N r t : ℝ) := 1/(Origin.root N)^177 + 1/(Origin.root N)^86*Real.exp (r-t)
def markedSlice (N r t : ℝ) := 1/(Origin.root N)^118 + 1/(Origin.root N)^64*Real.exp (r-t)

def Approximates (s N σ r t : ℝ) (k : I) (X Y : Column) :=
  shade s k * ‖X.1 - Y.1‖ ≤ plainSlice N r t ∧
  shade s k * ‖X.2 - Y.2‖ ≤ σ*markedSlice N r t

def PairReadings (μ : Measure Ω) (V : Channels Ω) (N σ r t : ℝ) (L : Coordinates.Kinetic) : Prop :=
  let b := base μ V
  let v := mark μ V σ
  let s := radiusTime t
  line μ V 0 0 = central b v σ ∧
  ∀ k : I, let c := shifted s b v σ L k
           Approximates s N σ r t k (line μ V 0 k) c ∧
           Approximates s N σ r t k (leftPair μ V k) c ∧
           Approximates s N σ r t k (rightPair μ V k) c ∧
           Approximates s N σ r t k (offsetPair μ V k) c

def MeanSlice (μ : Measure Ω) (V : Channels Ω) (N σ r u t : ℝ) (L : Coordinates.Kinetic) : Prop :=
  let s := radiusTime t
  ∀ k : I,
    shade s k ^ 2 * (s * ‖Z μ V k‖) ≤ 1/(Origin.root N)^91 ∧
    shade s k ^ 2 * (s * ‖B μ V k + (σ:ℂ)*metricSymbol L k‖) ≤
      σ*((1+(u-t))/(Origin.root N)^28 + (Origin.root N)^14*Real.exp (r-t))

end Critical.Tangent.Cubic.Feed.Scalar

