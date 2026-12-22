import Critical.TransitArcScalarShapes
import Critical.TransitArcScalarFixedWindow
import Critical.TransitArcScalarAbsorb
import Critical.TransitArcScalarRates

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

def join (a : RealAxis.HeatSymbol) (t : ℝ) (F : I → I → I → ℂ) (k : I) :=
  (coeff a t k * wheel F 0 0 k).re

def contact (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : Channels Ω) (t : ℝ) :=
  (4*coeff a t 0*plain μ V 0 0*Z μ V 0).re

def contactMark (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : Channels Ω) (t σ : ℝ) :=
  (4*coeff a t 0*vertex μ V 0 0 0).re/σ

def Splits (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : Channels Ω)
    (t σ : ℝ) (L : Coordinates.Kinetic) (D : ℝ) : Prop :=
  let b := base μ V
  let v := mark μ V σ
  let s := radiusTime t
  |contact μ a V t + 8*continuum*b^2| ≤ D ∧
  |contactMark μ a V t σ + 16*continuum*b*v - 3*trMark L*continuum*b^2| ≤ D ∧
  (∀ T : Finset I, (∑ k ∈ T,
    |join a t (triangle μ V) k - b^2 * weightedSix s k|) ≤ D) ∧
  (∀ T : Finset I, (∑ k ∈ T,
    |join a t (variation μ V) k/σ -
      (2*b*v * weightedSix s k + b^2*insertedSix L s k)|) ≤ D)

private theorem full {f g : I → ℝ} {x y D : ℝ}
    (hf : HasSum f x) (hg : HasSum g y)
    (h : ∀ T : Finset I, (∑ k ∈ T, |f k - g k|) ≤ D) :
    |x-y| ≤ D := by
  exact le_of_tendsto ((hf.sub hg).abs) (.of_forall fun T =>
    (Finset.abs_sum_le_sum_abs _ _).trans (h T))

theorem Splits.contractions {D : ℝ} (h : Splits μ a (Y t) t σ L D)
    (h₀ : Loops μ a t Y) (hu : radiusTime t ≤ 1/12) :
    let b := base μ (Y t)
    let v := mark μ (Y t) σ
    let s := radiusTime t
    let d := ∑' k, wire none s k
    let e := ∑' k, fixedTerm L s k
    |growth μ a t (Y t)-d*b^2| +
      |response μ a t (Y t) σ-(2*d*b*v+e*b^2)| ≤ 4*D := by
  intro b v s d e
  obtain ⟨hb,hv,ht,hv'⟩ := h
  have he := weighted_series (pos t)
  have he' := inserted_series L (pos t) hu
  have hp : HasSum (join a t (triangle μ (Y t)))
      (rotation a t (triangle μ (Y t)) 0 0).re :=
    Complex.reCLM.hasSum ((h₀.regular 0 0).series.hasSum)
  have hq : HasSum (join a t (variation μ (Y t)))
      (rotation a t (variation μ (Y t)) 0 0).re :=
    Complex.reCLM.hasSum ((h₀.tangent 0 0).series.hasSum)
  have h₁ := full hp (he.mul_left (b^2)) ht
  have h₂ := full (hq.div_const σ)
    ((he.mul_left (2*b*v)).add (he'.mul_left (b^2))) hv'
  change |contact μ a (Y t) t + 8*continuum*b^2| ≤ D at hb
  change |contactMark μ a (Y t) t σ + 16*continuum*b*v - 3*trMark L*continuum*b^2| ≤ D at hv
  change |(rotation a t (triangle μ (Y t)) 0 0).re - b^2*(d+8*continuum)| ≤ D at h₁
  change |(rotation a t (variation μ (Y t)) 0 0).re/σ -
    (2*b*v*(d+8*continuum)+b^2*(e-3*trMark L*continuum))| ≤ D at h₂
  rw [growth,response,Complex.add_re,Complex.add_re,add_div]
  unfold contact at hb
  unfold contactMark at hv
  refine le_trans (b:=2*D+2*D) (add_le_add ?_ ?_) (by linarith)
  · rw [abs_le] at hb h₁ ⊢
    constructor <;> linarith only [hb,h₁]
  rw [abs_le] at hv h₂ ⊢
  constructor <;> linarith only [hv,h₂]

end Critical.Tangent.Cubic.Feed.Scalar
