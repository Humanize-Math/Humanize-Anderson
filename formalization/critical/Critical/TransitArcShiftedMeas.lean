import Critical.TransitArcShiftedCell

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShiftMeasSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcShiftMeasOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed

open Shield.Alarm Modes

theorem unit_measurable (hs : Secure d t a M) :
    Measurable (fun z => reaction d t a z unitVector) :=
  ((ContinuousLinearMap.apply ℂ E₀ unitVector).continuous.measurable.comp hs.measurable)

theorem read_measurable (p : Cover ρ) (hs : Secure d t a M) (i : Fin p.n) :
    Measurable (cellRead p d t a i) := by
  have hh : Continuous (fun x : E₀ => (⟪slice p i unitVector,x⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  exact (measurable_const.mul (hh.measurable.comp (unit_measurable hs))).div_const _

theorem tile_measurable (p : Cover ρ) (hs : Secure (b r) t a M)
    (ht : Secure (f r) t a H) (i : Fin p.n) :
    Measurable (tile p b f r t a i) := by
  have hu := (slice_continuous p i).measurable.comp (unit_measurable hs)
  have he := (measurable_operator_apply_random (f r).V (f r).meas hu).sub
    (measurable_operator_apply_random (b r).V (b r).meas hu)
  have h₀ : Continuous (fun z : E₀ × E₀ => (⟪z.1,z.2⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
  change Measurable (fun z => tile p b f r t a i z)
  simp only [tile,cut,quadratic,correction,ContinuousLinearMap.sub_apply]
  exact (measurable_const.mul
    (h₀.measurable.comp ((unit_measurable ht).prodMk he))).neg.div_const _

end Drop
end Critical.LinearFlow.Meter
