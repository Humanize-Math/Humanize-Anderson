import Critical.TransitArcLoopGap
import Critical.TransitArcLoopAxis
import Critical.FastWaveMove

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


open LinearFlow.Meter

variable {Y : ℝ → Channels Ω} {J : ℝ → Coordinates.Kinetic} {L : Coordinates.Kinetic}

theorem Loops.shift_deriv (h : Loops μ a t Y) {d : ℝ → ℂ} {b : ℂ}
    (hd : HasDerivAt d b t) (k l : I) :
    HasDerivAt (fun s => gap μ a s (Y s) (d s) k l)
      (gapSpeed μ a t (Y t) (d t) k l + factor a t * b * C μ (Y t) l) t := by
  have hf : HasDerivAt (factor a) (2 * coeff a t 0) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Shield.Alarm.Mass.link_deriv a t 0)).const_mul 2
  have hp := (h.regular 0 l).deriv
  have he := (h.gap_deriv (d t) k l).add ((hf.mul (hd.sub_const (d t))).mul hp)
  convert he using 1
  · funext u
    unfold gap C plain
    ring
  simp only [C,plain,sub_self,mul_zero,zero_mul,zero_add,add_zero]

def contrastRate (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (d b : ℂ) (k l : I) :=
  gapSpeed μ a t V d k l + gapSpeed μ a t V d (-k) l + 2 * factor a t * b * C μ V l

theorem Loops.contrast_deriv (h : Loops μ a t Y) (hj : HasDerivAt J L t) (k l : I) :
    HasDerivAt (fun s => contrast μ a s (Y s) (metricSymbol (J s) k) k l)
      (contrastRate μ a t (Y t) (metricSymbol (J t) k) (metricSymbol L k) k l) t := by
  have hd : HasDerivAt (fun s => (metricSymbol (J s) k : ℂ)) (metricSymbol L k : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((symbolTest k).hasFDerivAt.comp_hasDerivAt t hj)
  convert (h.shift_deriv hd k l).add (h.shift_deriv hd (-k) l) using 1
  unfold contrastRate
  ring

end Critical.Tangent.Cubic.Feed
