import Critical.TangentFlowSource


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowEquationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

/-- The screened resolvent equation in each pair of Fourier coordinates,
including its linearization. This condition is pointwise in the sample
before integration and requires no a priori cumulant flow equation. -/
structure Equation (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ)
    (A : Ω → ℝ) (W : ℝ → Channels Ω) : Prop where
  rows : ∀ i j, Jet μ a t A (fun s => W s i j)
    (fun l => (W t i l).chain (W t l j))

namespace Equation
variable {A : Ω → ℝ} {W : ℝ → Channels Ω} [IsFiniteMeasure μ]

theorem covariance (h : Equation μ a t A W) :
    HasDerivAt (fun z => variance μ (W z)) (connected μ a t (W t)) t := by
  have he : Trace a t (fun z => variance μ (W z)) (varianceSource μ (W t)) := by
    refine ((h.rows 0 0).double (h.rows 0 0)).congr ?_
    intro l
    rw [d2_swap,chain_source2 (h.rows 0 0) (h.rows 0 l) (h.rows l 0),varianceSource,two_mul]
  exact he.derivative

theorem cubic (h : Equation μ a t A W) (k : I) :
    HasDerivAt (fun z => third μ (W z) k) (transport μ a t (W t) k) t := by
  have he : Trace a t (fun z => third μ (W z) k) (thirdSource μ (W t) k) := by
    refine ((h.rows 0 0).three (h.rows 0 k) (h.rows k 0)).congr ?_
    intro l
    rw [d3_roll,d3_tail (μ:=μ) (W t 0 0) ((W t 0 l).chain (W t l k)),
      chain_source3 (h.rows 0 k) (h.rows k 0) (h.rows 0 l) (h.rows l 0),
      chain_source3 (h.rows 0 0) (h.rows k 0) (h.rows 0 l) (h.rows l k),
      chain_source3 (h.rows 0 0) (h.rows 0 k) (h.rows k l) (h.rows l 0),thirdSource]
  exact he.derivative

theorem smooth {s D g H M : ℝ} (hst : s ≤ t)
    (hc : ∀ u ∈ Set.Icc s t, PieceAt μ D g H M u (W u))
    (he : ∀ u ∈ Set.Icc s t, ∃ E, Equation μ a u E W) :
    Smooth μ a W D g H M s t :=
  ⟨hst,hc,fun k u hu => (he u hu).elim fun _ h => h.cubic k,
    fun u hu => (he u hu).elim fun _ h => h.covariance⟩

end Equation


end Critical.Tangent.Cubic
