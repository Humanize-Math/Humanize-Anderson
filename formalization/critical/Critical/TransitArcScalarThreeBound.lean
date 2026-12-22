import Critical.TransitArcScalarMeanPrice
import Critical.TransitArcScalarFieldEstimate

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


def MeanError (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : Channels Ω)
    (N σ r t : ℝ) (L : Coordinates.Kinetic) (k : I) :=
  let s := radiusTime t
  let X := threeMeans μ V a t k
  let Y := kineticPart s (base μ V) σ L k
  ‖X.1-Y.1‖ ≤ cornerCost N r t 124*weight s k ∧
  (‖plainRemainder μ V t k‖ ≤ 4*cornerCost N r t 121*weight s k →
    ‖X.2-Y.2‖ ≤ σ*(cornerCost N r t 114*weight s k))

theorem MeanSlice.three (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4*(H)/N)) (h : MeanSlice μ V N σ r t t L)
    (ht : ThirdCap μ V N σ r t) (k : I) :
    MeanError μ a V N σ r t L k := by
  obtain ⟨hb,hv⟩ := h.fields hn hs hl ha k
  obtain ⟨hp,hq,hd⟩ := ht k
  obtain ⟨hz,hx⟩ := three_cost hn hs (weight_pos (pos t) k).le hb hv hp hq hd
    (norm_nonneg _) (norm_nonneg _)
  obtain ⟨h₀,h₁⟩ := fields_eq μ V a t σ L k
  constructor
  · rw [h₀,norm_mul]
    exact hz
  intro he
  rw [h₁]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,norm_mul]
  exact (add_le_add le_rfl (mul_le_mul (kinetic_norm hs (pos t) hl k) he
    (norm_nonneg _) (by positivity))).trans hx

end Critical.Tangent.Cubic.Feed.Scalar
