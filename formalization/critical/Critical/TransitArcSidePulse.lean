import Critical.TransitArcShiftedCell

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSidePulseSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcSidePulseOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed


open Shield.Alarm
variable {Y : Ω → ℝ} {K J D₀ E U τ : ℝ} {p : Cover ρ}

def sideEntry (p : Cover ρ) (i : Fin p.n) (a : Coordinates.Kinetic) (t : ℝ)
    (Q : Op) :=
  (refSum t a 0)^2*(⟪slice p i unitVector,Q unitVector⟫_ℂ).re/ρ^2

theorem sideEntry_cont (p : Cover ρ) (i : Fin p.n) (a : Coordinates.Kinetic) (t : ℝ) :
    Continuous (sideEntry p i a t) := by
  have hh : Continuous (fun Q : Op => Q unitVector) :=
    continuous_id.clm_apply continuous_const
  exact (continuous_const.mul
    (Complex.continuous_re.comp (continuous_const.inner hh))).div_const _

def cellPulse (p : Cover ρ) (d : Modes.Sample Ω) (t : ℝ) (a L : Coordinates.Kinetic)
    (P : Ω → Op) (σ : ℝ) (i : Fin p.n) (z : Ω) :=
  sideEntry p i a t (motion d t a L P σ z)

theorem side_entry (p : Cover ρ) (i : Fin p.n) (b : ℝ → Modes.Sample Ω)
    (r t : ℝ) (a L : Coordinates.Kinetic) (σ h : ℝ) (z : Ω) :
    cellSlope p b r t a L σ h i z =
      sideEntry p i a t (h⁻¹ • (stepped b r t a L σ h z - reaction (b r) t a z)) := by
  simp only [sideEntry,cellSlope,cellRead,shift_price,ContinuousLinearMap.smul_apply,
    ← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul,
    ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,stepped]
  ring

theorem side_limit (p : Cover ρ) (i : Fin p.n) (ht : 0 < t)
    (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (h₁ : ∀ᶠ u in 𝓝 r, Secure (b u) t a M)
    (h₂ : ∀ᶠ h in 𝓝[>] (0:ℝ), Secure (b (shiftBy r σ h)) t (a + h • L) M)
    (hp : HasDerivAt (fun u => reaction (b u) t a z) (P z) r) :
    Tendsto (fun h => cellSlope p b r t a L σ h i z) (𝓝[>] 0)
      (𝓝 (cellPulse p (b r) t a L P σ i z)) := by
  simp only [side_entry,cellPulse]
  exact (sideEntry_cont _ _ _ _).continuousAt.tendsto.comp (step_motion ht ha hl h₁ h₂ hp)

end Drop
end Critical.LinearFlow.Meter
