import Critical.TransitArcLoopVersion

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


open Shield.Alarm.Mass (link_deriv)

def tilt (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω) (k : I) :=
  coeff a t k * B μ V k

def cubicGap (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (d : ℂ) (k l : I) :=
  rotation a t (variation μ V) k l - rotation a t (variation μ V) 0 l +
    factor a t * d * rotation a t (triangle μ V) 0 l

/-- Only the corrected kinetic increment survives in the final term.
The factor multiplying the zero-mode covariance contains no internal
frequency derivative of the kinetic input. -/
def gapSpeed (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (d : ℂ) (k l : I) :=
  cubicGap μ a t V d k l +
  2 * (P μ a t V k + P μ a t V l) * gap μ a t V d k l +
  2 * (P μ a t V k - P μ a t V 0) * (marked μ V 0 l - factor a t * d * C μ V l) +
  2 * (tilt μ a t V k + tilt μ a t V l) * (plain μ V k l - C μ V l) +
  2 * (tilt μ a t V k - tilt μ a t V 0 + coeff a t 0 * d) * C μ V l

variable {Y : ℝ → Channels Ω}

theorem Loops.gap_deriv (h : Loops μ a t Y) (d : ℂ) (k l : I) :
    HasDerivAt (fun s => gap μ a s (Y s) d k l) (gapSpeed μ a t (Y t) d k l) t := by
  have hd : HasDerivAt (factor a) (2 * coeff a t 0) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (link_deriv a t 0)).const_mul 2
  have hp := (h.regular 0 l).deriv
  have he := ((h.tangent k l).deriv.sub (h.tangent 0 l).deriv).add
    ((hd.mul_const d).mul hp)
  change HasDerivAt (fun s => marked μ (Y s) k l - marked μ (Y s) 0 l +
    factor a s * d * plain μ (Y s) 0 l) _ t
  convert he using 1
  unfold gapSpeed cubicGap gap vertex P tilt marked plain C
  ring

end Critical.Tangent.Cubic.Feed
