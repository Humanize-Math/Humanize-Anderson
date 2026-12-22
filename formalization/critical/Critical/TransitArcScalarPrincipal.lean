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


def tiltAt (s : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  metricSymbol L k*cutoffGreenSymbol s (massiveFrequency 1 k)

def central (b v σ : ℝ) : Column := (b,(σ:ℂ)*v)

def shifted (s b v σ : ℝ) (L : Coordinates.Kinetic) (k : I) : Column :=
  central b (v-2*tiltAt s L k*b) σ

def principal (s b v σ : ℝ) (L : Coordinates.Kinetic) (k : I) : Column :=
  let c := shifted s b v σ L k
  (4*(main s k:ℂ)) • cross c c +
    (2*(main s 0:ℂ)) • cross (central b v σ) c

def kineticPart (s b σ : ℝ) (L : Coordinates.Kinetic) (k : I) : Column :=
  (0,-2*(main s k:ℂ)*σ*metricSymbol L k*template b s k)

def mismatch (s : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  4*tiltAt s L k*(2*s-main s 0) +
  4*(metricSymbol L k*main s k)*(s-cutoffGreenSymbol s 1)

def plainLag (s b β : ℝ) (k : I) := -(2*b*β*kernelSum s k)
def markedLag (s b v β ν : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  b^2 * mismatch s L k -
    ((2*β*v+2*b*ν)*kernelSum s k + 2*b*β*insertedSum s L k)

theorem principal_balance (s b v β ν σ : ℝ) (L : Coordinates.Kinetic) (k : I) :
    let p := principal s b v σ L k + kineticPart s b σ L k
    p.1 - (plainSlope s b β k : ℂ) = (plainLag s b β k : ℂ) ∧
    p.2 - (σ:ℂ)*markedSlope s b v β ν L k = (σ:ℂ)*markedLag s b v β ν L k := by
  intro p
  simp only [p,principal,kineticPart,cross,shifted,central,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,plainSlope,markedSlope,plainLag,markedLag,
    mismatch,hkMark,hkSum,tiltAt,template,kernelSum]
  push_cast
  constructor <;> ring

end Critical.Tangent.Cubic.Feed.Scalar
