import Critical.TransitArcSideIntegrate
import Critical.TransitArcSideRare
import Critical.TransitArcShortTest

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSideRawSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcSideRawOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed


open Shield.Alarm
variable {Y : Ω → ℝ} {K J D₀ E U τ : ℝ} {p : Cover ρ}

def sideRaw (p : Cover ρ) (P : Ω → Op) (i : Fin p.n) (z : Ω) :=
  (⟪slice p i unitVector,P z unitVector⟫_ℂ).re

theorem side_raw_integrable (p : Cover ρ) (i : Fin p.n) (hp : Mark P) :
    Integrable (fun z => (sideRaw p P i z)^4) μ := by
  obtain ⟨J,_,hj⟩ := hp.bounded
  have hh : Continuous (fun x : E₀ => (⟪slice p i unitVector,x⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  refine side_integrable (hh.measurable.comp (hp.measurable unitVector))
    (A:=‖slice p i unitVector‖*J) ?_ 4
  intro z
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (replay_unit_le (hj z)) (norm_nonneg _)))

theorem side_raw_split (p : Cover ρ) (i : Fin p.n)
    (d : Modes.Sample Ω) (t : ℝ) (a L : Coordinates.Kinetic)
    (P : Ω → Op) (σ : ℝ) (z : Ω) :
    cellPulse p d t a L P σ i z = (refSum t a 0)^2/ρ^2 * σ⁻¹ * sideRaw p P i z +
      cellPulse p d t a L 0 σ i z := by
  simp only [cellPulse,sideEntry,sideRaw,motion,movingPulse,Pi.zero_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
    inner_sub_right,inner_smul_right,Complex.re_ofReal_mul,Complex.sub_re,
    ContinuousLinearMap.zero_apply,inner_zero_right,Complex.zero_re]
  ring

def RawMoment (p : Cover ρ) (μ : Measure Ω) (P : Ω → Op) (σ A : ℝ) : Prop :=
  ∀ i, (∫ z, (sideRaw p P i z)^4 ∂μ) ≤ (ρ^6*σ*A)^4

theorem side_fourth_upper {x y : ℝ} (hy : |y| ≤ B) :
    (x+y)^4 ≤ 8*(x^4+B^4) := by
  have h₀ : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith only [sq_nonneg (x-y)]
  have he := pow_le_pow_left₀ (abs_nonneg _) hy 4
  rw [Even.pow_abs (by decide : Even 4)] at he
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h₀ 2,sq_nonneg (x^2-y^2),he]

end Drop
end Critical.LinearFlow.Meter
