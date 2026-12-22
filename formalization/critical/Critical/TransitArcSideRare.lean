import Critical.TransitArcShiftedEntry

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSideRareSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcSideRareOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed


open Shield.Alarm
variable {Y : Ω → ℝ} {K J D₀ E U τ : ℝ} {p : Cover ρ}

theorem side_integrable (hm : Measurable X) (hb : ∀ z, |X z| ≤ A) (k : ℕ) :
    Integrable (fun z => (X z)^k) μ :=
  (integrable_const (A^k)).mono' (hm.pow_const k).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb z) _)

theorem side_square (hm : Measurable X) (hb : ∀ z, |X z| ≤ A)
    (hu : 1 ≤ U) (hx : (∫ z, (X z)^4 ∂μ) ≤ U) :
    (∫ z, (X z)^2 ∂μ) ≤ U := by
  have he : (∫ z, 2*(X z)^2 ∂μ) ≤ ∫ z, (X z)^4 + 1 ∂μ := by
    refine integral_mono ((side_integrable hm hb 2).const_mul 2)
      ((side_integrable hm hb 4).add (integrable_const _)) ?_
    intro z
    change 2*(X z)^2 ≤ (X z)^4 + 1
    nlinarith only [sq_nonneg ((X z)^2-1)]
  rw [integral_const_mul,integral_add (side_integrable hm hb 4) (integrable_const _),
    integral_const] at he
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at he
  linarith only [he,hx,hu]

theorem side_fourth (hm : Measurable X) (hb : ∀ z, |X z| ≤ A)
    (hn : Measurable Y) (hc : ∀ z, |Y z| ≤ B)
    (hx : (∫ z, (X z)^4 ∂μ) ≤ U) (hy : (∫ z, (Y z)^4 ∂μ) ≤ U) :
    (∫ z, (X z-Y z)^4 ∂μ) ≤ 16*U := by
  have hd (z) : |X z - Y z| ≤ A+B := (abs_sub _ _).trans (add_le_add (hb z) (hc z))
  have hi := side_integrable (μ:=μ) hm hb 4
  have hj := side_integrable (μ:=μ) hn hc 4
  have he : (∫ z, (X z-Y z)^4 ∂μ) ≤ ∫ z, 8*((X z)^4+(Y z)^4) ∂μ := by
    refine integral_mono (side_integrable (hm.sub hn) hd 4)
      ((hi.add hj).const_mul 8) ?_
    intro z
    change (X z-Y z)^4 ≤ 8*((X z)^4+(Y z)^4)
    have h₀ : (X z-Y z)^2 ≤ 2*((X z)^2+(Y z)^2) := by
      nlinarith only [sq_nonneg (X z+Y z)]
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h₀ 2,sq_nonneg ((X z)^2-(Y z)^2)]
  rw [integral_const_mul,integral_add hi hj] at he
  linarith only [he,hx,hy]

end Drop
end Critical.LinearFlow.Meter
