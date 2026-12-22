import Critical.TransitArcLoopVary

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
local notation "dir" => TwoLoop.Return.Difference.direction

def Aligned (μ : Measure Ω) (V : Channels Ω) (d : ℂ) (k : I) :=
  B μ V k + B μ V (-k) = 2 * (B μ V 0 - d)

theorem align_project (hr : ∀ i, conj (B μ V i) = B μ V i) (i j : Fin 4) :
    Aligned μ V (metricSymbol (Match.project (paired μ V)) (dir i j)) (dir i j) := by
  let L := Match.project (paired μ V)
  have he := paired_bound μ V L i j
  simp only [L,sub_self,norm_zero,mul_zero,abs_nonpos_iff,increment,Complex.add_re,
    Complex.sub_re,Complex.ofReal_re] at he
  have hp (l) : (B μ V l).im = 0 := by
    have hu := congrArg Complex.im (hr l)
    rw [Complex.conj_im] at hu
    linarith only [hu]
  unfold Aligned
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
      Complex.sub_re,Complex.ofReal_re,zero_mul,sub_zero]
    linarith only [he]
  simp [Complex.mul_im,hp]

def reflectedPlain (μ : Measure Ω) (V : Channels Ω) (k l : I) :=
  plain μ V k l + plain μ V (-k) l - 2*C μ V l

def crossTerm (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (k l : I) :=
  (tilt μ a t V k - tilt μ a t V 0) * (plain μ V k l - C μ V l)

def plainForce (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (k l : I) :=
  2 * ((tilt μ a t V 0 + tilt μ a t V l) * reflectedPlain μ V k l +
    crossTerm μ a t V k l + crossTerm μ a t V (-k) l)

def baseForce (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (d : ℂ) (k l : I) :=
  4 * (P μ a t V k - P μ a t V 0) * (marked μ V 0 l - factor a t * d * C μ V l)

def metricForce (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω)
    (d b : ℂ) (k l : I) :=
  (4 * (coeff a t k - coeff a t 0) * (B μ V 0 - d) + 2 * factor a t * b) * C μ V l

variable {k : I} {d : ℂ}

theorem Aligned.tilt_sum (h : Aligned μ V d k) (hc : coeff a t (-k) = coeff a t k) :
    tilt μ a t V k + tilt μ a t V (-k) = 2 * coeff a t k * (B μ V 0 - d) := by
  unfold Aligned at h
  rw [tilt,tilt,hc,← mul_add,h]
  ring

theorem Aligned.cancel (h : Aligned μ V d k) (hc : coeff a t (-k) = coeff a t k)
    (hr : Reflected μ a t V) (b : ℂ) (l : I) :
    contrastRate μ a t V d b k l =
      2 * (P μ a t V k + P μ a t V l) * contrast μ a t V d k l +
      (cubicGap μ a t V d k l + cubicGap μ a t V d (-k) l) +
      plainForce μ a t V k l + baseForce μ a t V d k l + metricForce μ a t V d b k l := by
  have hu : tilt μ a t V (-k) = 2 * coeff a t k * (B μ V 0 - d) - tilt μ a t V k :=
    eq_sub_of_add_eq (by rw [add_comm]; exact h.tilt_sum hc)
  unfold contrastRate gapSpeed contrast plainForce reflectedPlain crossTerm baseForce metricForce
  rw [(hr k).1,hu,show tilt μ a t V 0 = coeff a t 0 * B μ V 0 from rfl]
  ring

end Critical.Tangent.Cubic.Feed
