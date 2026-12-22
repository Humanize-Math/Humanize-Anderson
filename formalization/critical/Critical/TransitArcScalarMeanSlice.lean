import Critical.TransitArcScalarMeanPrediction
import Critical.TransitArcScalarMeanConnection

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


open Warm (shade)
open Set
variable {tick : ℕ → ℝ} {i j : ℕ} {U : ℕ → ℝ → Channels Ω} {f u y : ℝ} {l m : ℕ}
    {G : ℕ → ℝ → I → ℝ}

theorem MeanTravel.slice
    (h : MeanTravel (fun n z => paired μ (U n z)) G tick i j N σ r y f)
    (hl : i ≤ l) (hm : m ≤ j) (hlm : l ≤ m)
    (ht : t ∈ Icc (tick l) (tick (l+1))) (hu : u ∈ Icc (tick m) (tick (m+1)))
    (hr : r ≤ t) (hy : u ≤ y) (htu : t ≤ u)
    (hp : Match.project (paired μ (U m u)) = σ • L) (hL : ‖L‖ ≤ 1)
    (he : RealMean μ (U l t))
    (hb : radiusTime t*‖Feed.B μ (U l t) 0‖ ≤ σ/(H)^29)
    (hz : ∀ k, radiusTime t * shade (radiusTime t) k^2 * ‖Z μ (U l t) k‖ ≤ 1/(H)^91) :
    MeanSlice μ (U l t) N σ r u t L := by
  have ha : ‖Match.project (paired μ (U m u))‖ ≤ σ := by
    rw [hp,norm_smul,Real.norm_of_nonneg h.positive]
    exact mul_le_of_le_one_right h.positive hL
  rw [he 0,Complex.norm_real,Real.norm_eq_abs] at hb
  intro k
  constructor
  · rw [← mul_assoc,mul_comm (shade _ _ ^ 2)]
    exact hz k
  rw [he k,← Complex.ofReal_mul,← symbol_scale,← hp,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  exact h.prediction hl hm hlm ht hu hr hy htu ha hb k

end Critical.Tangent.Cubic.Feed.Scalar
