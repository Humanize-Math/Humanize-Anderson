import Critical.TransitArcScalarMotionPrice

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

def MotionSpeed (μ : Measure Ω) (Y : ℝ → Channels Ω) (N σ r t : ℝ)
    (Q : ℝ → Coordinates.Kinetic) :=
  ∀ k, Speed (fun z => plainRemainder μ (Y z) z k) N 1 r t k 121 ∧
    (‖plainRemainder μ (Y t) t k‖ ≤ 4*cornerCost N r t 121*weight (radiusTime t) k →
      Speed (fun z => markedRemainder μ (Y z) σ z (Q z) k) N σ r t k 111)

theorem motion_control (hn : Wide N) (hs : 0 < σ)
    (h : Loops μ a t Y)
    (hf : ∀ k, SplitSpeed μ a Y N σ r t k)
    (he : ∀ k, Defect μ a (Y t) N σ r t (Q t) k)
    (hb : |base μ (Y t)| ≤ 1/(H)^99)
    (hq₀ : HasDerivAt Q D t) (hd₀ : ‖D‖ ≤ 1/(H)^35) :
    MotionSpeed μ Y N σ r t Q := by
  intro k
  refine ⟨(control_defect hn hs h hf he k).1,?_⟩
  intro hz
  obtain ⟨_,hr,_,h₁⟩ := hf k
  have hv := (he k).2 hz
  have hp := base_deriv h
  have hq := mark_deriv h σ
  have hw := (weight_pos (pos t) k).le
  let z := mainSpeed μ a (Y t) t k
  let P := markedSlope (radiusTime t) (base μ (Y t)) (mark μ (Y t) σ)
    (growth μ a t (Y t)) (response μ a t (Y t) σ) (Q t) k
  let R := (base μ (Y t))^2 * insertedSum (radiusTime t) D k
  have ht := hr.hasDerivAt.sub ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (motion_template hp hq hq₀ k)).const_mul (σ:ℂ))
  refine ⟨ht.differentiableAt,?_⟩
  rw [show deriv (fun u => markedRemainder μ (Y u) σ u (Q u) k) t = _ from ht.deriv]
  change ‖_ - (σ:ℂ)*((P+R:ℝ):ℂ)‖ ≤ _
  have hu : ‖(σ:ℂ)*((P:ℂ)) - (σ:ℂ)*((P+R:ℝ):ℂ)‖ ≤
      σ*(cornerCost N r t 132*weight (radiusTime t) k) := by
    rw [← mul_sub,← Complex.ofReal_sub,sub_add_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg hs.le,Complex.norm_real,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul_of_nonneg_left (motion_price hn (pos t) hb hd₀ k r t) hs.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((σ:ℂ)*(P:ℂ)) _).trans
    ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ z.2 _).trans
      (add_le_add h₁ hv)) hu).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (motion_budget hn r t) hw) hs.le]

end Critical.Tangent.Cubic.Feed.Scalar
