import Critical.TransitArcScalarCoarseDefect
import Critical.TransitArcScalarMotionControl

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


open Set
variable {tick : ℕ → ℝ} {a₀ m : ℕ} {y f : ℝ} {U : ℕ → ℝ → Channels Ω}
variable {Q : ℕ → ℝ → Coordinates.Kinetic}


structure Midpoint (μ : Measure Ω) (V : Channels Ω) (N σ r t : ℝ)
    (L : Coordinates.Kinetic) : Prop where
  center : Central μ V N σ t
  mean : MeanSlice μ V N σ r t t L
  pairs : PairReadings μ V N σ r t L

theorem Midpoint.defect [IsProbabilityMeasure μ] (hn : Wide N) (hs : 0 < σ)
    (hr : r ≤ t) (hl : ‖L‖ ≤ 1) (hu : radiusTime t ≤ 1/N)
    (ha : NearHeat a (4*(H)/N)) (hc : ∀ k, coeff a t (-k) = coeff a t k)
    (ht : Ordered.tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (h : Midpoint μ V N σ r t L) (k : I) :
    Defect μ a V N σ r t L k := by
  obtain ⟨hp,hm,hq⟩ := h
  have hb := (read_pairs hn ht k).1
  rw [hq.1] at hb
  obtain ⟨hb₀,hv₀⟩ := central_bound hs hb
  have hz : Size μ V N σ := ⟨hb₀,hv₀.trans (cheaper hn (by decide))⟩
  have hd := third_cap hn hs.le hr ht
  obtain ⟨hg,hv⟩ := hp.rates hn hs hz hd hq.1 a
  exact defect_of_rates hn hs hl hu hz hg hv k (hm.three hn hs.le hl ha hd k)
    (hq.six hn hs hl ht ha hc k)

theorem Comparison.motion [IsProbabilityMeasure μ]
    (h : Comparison μ U tick a₀ m N σ r y f)
    (hq : Directions Q tick a₀ m N r y)
    (ha : NearHeat a (4*(H)/N))
    (hc : ∀ t k, coeff a t (-k) = coeff a t k)
    (hs : radiusTime y ≤ 1/N)
    (ht : Each tick a₀ m r y (fun n t =>
      Ordered.tiers μ (U n t) (H) (1/Real.sqrt N) (duoScale N σ) r t))
    (hb : Each tick a₀ m r y (fun n t => Loops μ a t (U n)))
    (hf : Each tick a₀ m r y (fun n t => ∀ k, SplitSpeed μ a (U n) N σ r t k))
    (hm : Each tick a₀ m r y (fun n t => Midpoint μ (U n t) N σ r t (Q n t))) :
    Each tick a₀ m r y (fun n t => Tracked μ (U n t) N σ r t (Q n t)) := by
  apply h.moving hq
  intro n hn t ht' hu
  obtain ⟨D,hd,hD⟩ := hq.rate n hn t ht' hu
  have hl := hq.small n hn t ht' hu
  have he := (hm n hn t ht' hu).defect h.wide h.positive hu.1 hl
    ((earlier_radius hu.2).trans hs) ha (hc t) (ht n hn t ht' hu)
  exact motion_control h.wide h.positive (hb n hn t ht' hu) (hf n hn t ht' hu)
    he (h.size n hn t ht' hu).1 hd hD

end Critical.Tangent.Cubic.Feed.Scalar
