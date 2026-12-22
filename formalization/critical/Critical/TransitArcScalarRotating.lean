import Critical.TransitArcScalarIntegratedSplits
import Critical.TransitArcScalarContact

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

theorem close_axis (hs : 0 < σ) (hk : 0 < K)
    (h : ‖Match.project (paired μ (U m t)) - σ • L‖ ≤ 106*σ/(H)^2) :
    ‖K • actualAxis μ U (K*σ) m t - L‖ ≤ 106/(H)^2 := by
  have he : σ • (K • actualAxis μ U (K*σ) m t - L) =
      Match.project (paired μ (U m t)) - σ • L := by
    rw [smul_sub,smul_smul,mul_comm σ]
    exact congrArg (fun p => p-σ • L)
      (axis_scale (mul_pos hk hs) (fun n z => paired μ (U n z)) m t).symm
  rw [← he,norm_smul,Real.norm_of_nonneg hs.le] at h
  apply le_of_mul_le_mul_left _ hs
  exact h.trans_eq (by ring)

theorem Integrated.rotating [IsProbabilityMeasure μ]
    (h : Integrated μ U a tick a₀ m N (K*σ) r y)
    (hn : Wide N) (hs : 0 < σ) (hk : 0 < K) (hj : j ≤ m) (hu : u ≤ y-Real.log N)
    (hfix : FixedWindow N) (ha : ‖x‖ ≤ LinearFlow.Meter.radius) (hw₀ : ‖x‖ ≤ (H)/N)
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
  obtain ⟨hb,hv'⟩ := (h.readings n hx t ht hy).size hn (mul_pos hk hs) (h.tiers n hx t ht hy)
  have ht' := (earlier_radius hy.2).trans h.small
  have hu₀ : radiusTime t ≤ 1/12 := (hn.reach_one (pos t) ht').2.trans (by norm_num)
  obtain ⟨hd,hq⟩ := hfix x Q₀ (pos t) (hsmall t hv.2) ha hw₀ hl
  exact absorb hn hb (hv'.trans (cheaper hn (by decide : 25 ≤ 39))) hd hq
    ((hval.contractions hloop hu₀).trans_eq (by ring))

end Critical.Tangent.Cubic.Feed.Scalar
