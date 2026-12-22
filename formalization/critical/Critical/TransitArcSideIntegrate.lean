import Critical.TransitArcSidePulse

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSideIntegrateSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcSideIntegrateOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed


open Shield.Alarm
variable {Y : Ω → ℝ} {K J D₀ E U τ : ℝ} {p : Cover ρ}

def SideMoment (p : Cover ρ) (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ)
    (a L : Coordinates.Kinetic) (P : Ω → Op) (σ U : ℝ) : Prop :=
  ∀ i, (∫ z, (cellPulse p d t a L P σ i z)^4 ∂μ) < U

theorem SideMoment.shifts (g : SideMoment p μ (b r) t a L P σ U)
    (ht : 0 < t) (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (h₁ : ∀ᶠ u in 𝓝 r, Secure (b u) t a M)
    (h₂ : ∀ᶠ h in 𝓝[>] (0:ℝ), Secure (b (shiftBy r σ h)) t (a + h • L) M)
    (hp : ∀ᵐ z ∂μ, HasDerivAt (fun u => reaction (b u) t a z) (P z) r)
    (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i,
      Measurable (cellSlope p b r t a L σ h i) ∧ ∀ z, |cellSlope p b r t a L σ h i z| ≤ K) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, (∫ z, (cellSlope p b r t a L σ h i z)^4 ∂μ) ≤ U := by
  refine eventually_all.mpr ?_
  intro i
  have he : Tendsto (fun h => ∫ z, (cellSlope p b r t a L σ h i z)^4 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ z, (cellPulse p (b r) t a L P σ i z)^4 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K^4)
      (hb.mono (fun _ hu => ((hu i).1.pow_const 4).aestronglyMeasurable)) ?_
      (integrable_const _) ?_
    · filter_upwards [hb] with h hh
      exact Eventually.of_forall fun z => by
        rw [norm_pow,Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hh i).2 z) _
    filter_upwards [hp] with z hz
    exact (side_limit p i ht ha hl h₁ h₂ hz).pow 4
  exact he.eventually (ge_mem_nhds (g i))

end Drop
end Critical.LinearFlow.Meter
