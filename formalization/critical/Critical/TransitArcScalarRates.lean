import Critical.TransitArcScalarFace
import Critical.TransitArcScalarStep
import Critical.TransitArcLoopVersion

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ}

def growth (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω) :=
  (rotation a t (triangle μ V) 0 0 + 4*coeff a t 0*plain μ V 0 0*Z μ V 0).re

def response (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω) (σ : ℝ) :=
  (rotation a t (variation μ V) 0 0 + 4*coeff a t 0*vertex μ V 0 0 0).re / σ

theorem base_deriv (h : Loops μ a t Y) :
    HasDerivAt (fun u => base μ (Y u)) (growth μ a t (Y t)) t := by
  have he := (h.regular 0 0).deriv
  rw [show rotation a t (triangle μ (Y t)) 0 0 +
    2 * (coeff a t 0*(plain μ (Y t) 0 0*Z μ (Y t) 0) +
      coeff a t 0*(plain μ (Y t) 0 0*Z μ (Y t) 0)) =
    rotation a t (triangle μ (Y t)) 0 0 + 4*coeff a t 0*plain μ (Y t) 0 0*Z μ (Y t) 0 by ring] at he
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t he

theorem mark_deriv (h : Loops μ a t Y) (σ : ℝ) :
    HasDerivAt (fun u => mark μ (Y u) σ) (response μ a t (Y t) σ) t := by
  have he := (h.tangent 0 0).deriv
  rw [show rotation a t (variation μ (Y t)) 0 0 +
    2 * (coeff a t 0*vertex μ (Y t) 0 0 0 + coeff a t 0*vertex μ (Y t) 0 0 0) =
    rotation a t (variation μ (Y t)) 0 0 + 4*coeff a t 0*vertex μ (Y t) 0 0 0 by ring] at he
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t he).div_const _

def Errors (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : Channels Ω) (σ N d e r t : ℝ) : Prop :=
  let b := base μ V
  let v := mark μ V σ
  |growth μ a t V - d*b^2| + |response μ a t V σ - (2*d*b*v+e*b^2)| ≤ residual N r t

theorem riccati (h : Loops μ a t Y) (hb : Range K N d e (base μ (Y t)))
    (he : Errors μ a (Y t) σ N d e r t) :
    Riccati K N d e r (fun u => base μ (Y u)) (fun u => mark μ (Y u) σ) t := by
  let b := base μ (Y t)
  let v := mark μ (Y t) σ
  refine ⟨hb,growth μ a t (Y t)-d*b^2,response μ a t (Y t) σ-(2*d*b*v+e*b^2),?_,?_,he⟩
  · unfold b
    rw [add_comm,sub_add_cancel]
    exact base_deriv h
  unfold b v
  rw [add_comm,sub_add_cancel]
  exact mark_deriv h _

end Critical.Tangent.Cubic.Feed.Scalar
