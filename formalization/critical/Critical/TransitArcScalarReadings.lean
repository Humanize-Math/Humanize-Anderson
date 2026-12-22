import Critical.TransitArcScalarTerms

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


def Readings (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : Channels Ω)
    (N σ r t : ℝ) (L : Coordinates.Kinetic) : Prop :=
  Products μ a V t σ L (residual N r t/8) ∧
  PairReadings μ V N σ r t L ∧ MeanSlice μ V N σ r t t L

theorem Readings.defect [IsProbabilityMeasure μ] (hn : Wide N) (hs : 0 < σ)
    (hr : r ≤ t) (hl : ‖L‖ ≤ 1) (hu : radiusTime t ≤ 1/N)
    (ha : NearHeat a (4*(H)/N)) (hc : ∀ k, coeff a t (-k) = coeff a t k)
    (ht : Ordered.tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (h : Readings μ a V N σ r t L) (k : I) :
    Defect μ a V N σ r t L k := by
  obtain ⟨hp,hq,hm⟩ := h
  have hb := (read_pairs hn ht k).1
  rw [hq.1] at hb
  obtain ⟨hb₀,hv₀⟩ := central_bound hs hb
  have hz : Size μ V N σ := ⟨hb₀,hv₀.trans (cheaper hn (by decide))⟩
  have hd := third_cap hn hs.le hr ht
  exact defect_of_terms hn hs hl hu hz hd hp k (hm.three hn hs.le hl ha hd k)
    (hq.six hn hs hl ht ha hc k)

theorem Readings.control [IsProbabilityMeasure μ] (hn : Wide N) (hs : 0 < σ)
    (hr : r ≤ t) (hl : ‖L‖ ≤ 1) (hu : radiusTime t ≤ 1/N)
    (ha : NearHeat a (4*(H)/N)) (hc : ∀ k, coeff a t (-k) = coeff a t k)
    (ht : Ordered.tiers μ (Y t) (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (h : Readings μ a (Y t) N σ r t L) (ho : Loops μ a t Y)
    (hf : ∀ k, SplitSpeed μ a Y N σ r t k) :
    Controlled μ Y N σ r t L :=
  control_defect hn hs ho hf (h.defect hn hs hr hl hu ha hc ht)

end Critical.Tangent.Cubic.Feed.Scalar
