import PaperAlignment.CommonSafeFixed
import PaperAlignment.CommonSafeProducts
import PaperAlignment.CommonSafeFollowing
import Critical.TransitArcScalarRotating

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

open LinearFlow.Meter (leading leadingMark)
variable {u : ℝ} {j : ℕ}

namespace Drift
open Shield.Alarm.Mass (continuum)
variable {b v : ℝ}
theorem safe_products (hn : Wide N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1) (ht : radiusTime t ≤ 1/N)
    (h : line μ V 0 0 = central (base μ V) (mark μ V σ) σ)
    (hb : |base μ V| ≤ 1/(H)^99) (hv : |mark μ V σ| ≤ 1/(H)^75)
    (hz : |radiusTime t*(Z μ V 0).re + massModel (base μ V)| ≤ 4*cornerCost N r t 45)
    (hm : |radiusTime t*((Feed.B μ V 0).re / σ) + massTilt (base μ V) (mark μ V σ) L| ≤
      4*cornerCost N r t 14) (a : RealAxis.HeatSymbol) :
    Products μ a V t σ L (residual N r t/8) := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have h₀ : |massModel (base μ V)| ≤ 3*(1/(H)^99) :=
    ((mass_model_price _).trans hb).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h₁ : |massTilt (base μ V) (mark μ V σ) L| ≤ 3*(1/(H)^75) := by
    refine (mass_tilt_price hl _ _).trans ?_
    have he := hb.trans (cheaper hn (by decide : 75 ≤ 99))
    linarith only [he,hv]
  have h₂ := attenuate hn ht h₀ (by decide : 45+1 ≤ 99) hz a
  have h₃ := attenuate hn ht h₁ (by decide : 14+1 ≤ 75) hm a
  obtain ⟨hp,hq⟩ := contact_price h hs a L t
  refine ⟨?_,?_⟩
  · rw [hp]
    have he := absorb hn hb h₂ (by decide : 105 ≤ 99+45)
    linarith only [he,abs_nonneg (8*base μ V*
      (freeHeatSymbol (radiusTime t) (a.ω 0)*(radiusTime t*(Z μ V 0).re)+massModel (base μ V)))]
  rw [hq]
  exact (abs_add_le _ _).trans ((add_le_add (absorb hn hv h₂ (by decide : 105 ≤ 75+45))
    (absorb hn hb h₃ (by decide : 105 ≤ 99+14))).trans_eq (by ring))

end Drift

theorem SafeIntegrated.splits [IsProbabilityMeasure μ]
    (h : SafeIntegrated μ U a tick a₀ m N σ r y)
    (hn : Wide N) (hs : 0 < σ) (hj : j ≤ m) (hu : u ≤ y-Real.log N) :
    Each tick a₀ j r u (fun n t => Splits μ a (U n t) t σ (actualAxis μ U σ n t)
      (residual N r t/8)) := by
  intro n hn' t ht hv
  have hp := Real.log_nonneg hn.1
  have hx : n ∈ Icc a₀ m := ⟨hn'.1,hn'.2.trans hj⟩
  have hy : t ∈ Icc r y := ⟨hv.1,(hv.2.trans hu).trans (sub_le_self y hp)⟩
  have hl := h.directions.small n hx t ht hy
  have hm := h.readings n hx t ht hy
  have hu' := (earlier_radius hy.2).trans h.small
  obtain ⟨hb,_⟩ := hm.size hn hs (h.tiers n hx t ht hy)
  obtain ⟨h₀,h₁⟩ := (h.mass n hx t ht hy).interior hn (hv.2.trans hu)
  have he := Drift.safe_products hn hs hl hu' hm.pairs.1 hb (h.velocity n hx t ht hy) h₀ h₁ a
  exact ((h.tracked n hx t ht hy).triples hn).safe_splits hn hs hl h.heat hb
    (h.velocity n hx t ht hy) he

theorem SafeIntegrated.rotating [IsProbabilityMeasure μ]
    (h : SafeIntegrated μ U a tick a₀ m N (K*σ) r y)
    (hn : Wide N) (hs : 0 < σ) (hk : 0 < K) (hj : j ≤ m) (hu : u ≤ y-Real.log N)
    (hfix : SafeFixedWindow N) (ha : ‖x‖ ≤ LinearFlow.Meter.radius) (hw₀ : ‖x‖ ≤ 1/(H)^50)
    (hsmall : ∀ t, t ≤ u → Real.sqrt (radiusTime t) ≤ 1/N)
    (he : Each tick a₀ j r u (fun n z =>
      ‖Match.project (paired μ (U n z)) - σ • L‖ ≤ 106*σ/(H)^2)) :
    Each tick a₀ j r u (fun n t => ∃ Q : Coordinates.Kinetic, ‖Q‖ ≤ 1 ∧
      ‖K • Q-L‖ ≤ 106/(H)^2 ∧
      Errors μ a (U n t) (K*σ) N (LinearFlow.Meter.leading x) (LinearFlow.Meter.leadingMark x Q) r t) := by
  intro n hn' t ht hv
  have hp := Real.log_nonneg hn.1
  have hx : n ∈ Icc a₀ m := ⟨hn'.1,hn'.2.trans hj⟩
  have hy : t ∈ Icc r y := ⟨hv.1,(hv.2.trans hu).trans (sub_le_self y hp)⟩
  let Q₀ := actualAxis μ U (K*σ) n t
  have hl := h.directions.small n hx t ht hy
  refine ⟨Q₀,hl,close_axis hs hk (he n hn' t ht hv),?_⟩
  have hval := h.splits hn (mul_pos hk hs) hj hu n hn' t ht hv
  have hloop := h.loops n hx t ht hy
  obtain ⟨hb,_⟩ := (h.readings n hx t ht hy).size hn (mul_pos hk hs) (h.tiers n hx t ht hy)
  have ht' := (earlier_radius hy.2).trans h.small
  have hu₀ : radiusTime t ≤ 1/12 := (hn.reach_one (pos t) ht').2.trans (by norm_num)
  obtain ⟨hd,hq⟩ := hfix x Q₀ (pos t) (hsmall t hv.2) ha hw₀ hl
  exact safe_absorb hn hb (h.velocity n hx t ht hy) hd hq
    ((hval.contractions hloop hu₀).trans_eq (by ring))

end Critical.Tangent.Cubic.Feed.Scalar
