import Critical.TransitArcSideRare

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSideTruncSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcSideTruncOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed


open Shield.Alarm
variable {Y : Ω → ℝ} {K J D₀ E U τ : ℝ} {p : Cover ρ}

theorem side_truncate {Live : Fin p.n → Set Ω} (i : Fin p.n)
    (hw : 0 < ρ) (hu : ρ ≤ 1) (hd : 0 < D₀) (hj : 0 ≤ J) (ht : 0 < τ)
    (h₀ : ∀ l, MeasurableSet (Live l)) (ha : ∀ l, μ.real (Live l) ≤ J)
    (hm : Measurable X) (hb : ∀ z, |X z| ≤ A)
    (hx : (∫ z, (X z)^4 ∂μ) ≤ U)
    (hc : ∀ z, (∀ l ∈ neighborhood p i D₀, z ∉ Live l) → |X z| ≤ E) :
    (∫ z, (X z)^2 ∂μ) ≤ U/τ+τ*((2*D₀+1)^4*J)+E^2 := by
  let s := {z | E < |X z|}
  let Y := s.indicator X
  have hs : MeasurableSet s := measurableSet_lt measurable_const hm.abs
  have hn : Measurable Y := hm.indicator hs
  have hh (z) : |Y z| ≤ |X z| := by
    by_cases hz : z ∈ s
    · exact (congrArg abs (indicator_of_mem hz X)).le
    simp only [Y,indicator_of_not_mem hz,abs_zero,abs_nonneg]
  have hy z := (hh z).trans (hb z)
  have hy₀ : (∫ z, (Y z)^4 ∂μ) ≤ U := by
    refine le_trans (integral_mono (side_integrable hn hy 4) (side_integrable hm hb 4) ?_) hx
    intro z
    simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ (abs_nonneg _) (hh z) 4
  have hy' z (hz : ∀ l ∈ neighborhood p i D₀, z ∉ Live l) : Y z = 0 :=
    indicator_of_not_mem (show z ∉ s from not_lt.mpr (hc z hz)) X
  have hl := rare p i hw hu hd hj ht h₀ ha hn hy hy₀ hy'
  have hg := side_integrable (μ:=μ) hn hy 2
  have hv : (∫ z, (X z)^2 ∂μ) ≤ ∫ z, (Y z)^2 + E^2 ∂μ := by
    refine integral_mono (side_integrable hm hb 2) (hg.add (integrable_const _)) ?_
    intro z
    change (X z)^2 ≤ (Y z)^2 + E^2
    by_cases hz : z ∈ s
    · rw [show Y z = X z from indicator_of_mem hz X]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hh' : |X z| ≤ E := le_of_not_gt hz
    exact (sq_le_sq.mpr (hh'.trans (le_abs_self E))).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [integral_add hg (integrable_const _),integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hv
  exact hv.trans (add_le_add hl le_rfl)

end Drop
end Critical.LinearFlow.Meter
