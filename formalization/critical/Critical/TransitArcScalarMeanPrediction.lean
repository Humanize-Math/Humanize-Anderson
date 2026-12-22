import Critical.TransitArcScalarMeanTravel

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


open Warm (shade shade_pos shade_le)
open TwoLoop.Return.Difference.Fourth (remainder)
open Set
variable {tick : ℕ → ℝ} {i j : ℕ} {F G : ℕ → ℝ → I → ℝ} {f u y : ℝ} {k : I}
variable {l m : ℕ}

theorem MeanTravel.prediction (h : MeanTravel F G tick i j N σ r y f)
    (hl : i ≤ l) (hm : m ≤ j) (hlm : l ≤ m)
    (ht : t ∈ Icc (tick l) (tick (l+1))) (hu : u ∈ Icc (tick m) (tick (m+1)))
    (hr : r ≤ t) (hy : u ≤ y) (htu : t ≤ u)
    (hp : ‖Match.project (F m u)‖ ≤ σ) (hb : radiusTime t*|F l t 0| ≤ σ/(H)^29) (k : I) :
    pay (radiusTime t) k * |F l t k + metricSymbol (Match.project (F m u)) k| ≤
      σ*((1+(u-t))/(H)^28+(H)^14*Real.exp (r-t)) := by
  have ht' := htu.trans hy
  have hl' := hlm.trans hm
  rcases le_total (1/(H)^2) (Real.exp (r-t)) with hx|hx
  · have hf := (h.columns l ⟨hl,hl'⟩ t ht ⟨hr,ht'⟩).1 k
    exact first_estimate (F:=F l t) h.wide h.positive (pos t).le htu hx hf hp
  refine middle_estimate (F:=F l t) h.wide h.positive (pos t).le htu ?_ hb ?_
  · let z := recent N r t
    have hz : r ≤ z := le_max_left _ _
    have hz' : z ≤ t := recent_le h.wide hr
    obtain ⟨a,ha,ha'⟩ := earlier_face h.mono h.first ht hl ⟨hz,hz'⟩
    have hc : Finset.Ico a l ⊆ Finset.Ico i j := Finset.Ico_subset_Ico ha.1 hl'
    exact mean_recent (r:=r) (F:=F) (G:=G) h.wide h.positive hr
      ((earlier_radius ht').trans h.small) (show z = recent N r t from rfl) hx
      h.mono ha' ht ha.2 h.tiny ((Nat.cast_le.mpr (Finset.card_le_card hc)).trans h.count)
      (h.columns a ⟨ha.1,ha.2.trans hl'⟩ z ha' ⟨hz,hz'.trans ht'⟩)
      (h.speed_on ha.1 hl' hz ht') (h.moves_on ha.1 hl') (fun n hn => h.turns n (hc hn)) k
  exact (angle_integral (G:=G) (F:=F) (D:=σ/(H)^35) h.mono ht hu htu hlm
    (h.speed_on hl hm hr hy)).trans (add_le_add le_rfl (h.moves_on hl hm))

end Critical.Tangent.Cubic.Feed.Scalar
