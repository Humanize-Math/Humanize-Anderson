import Critical.TangentFlowSpacePairCosts
import Critical.TangentFlowSpaceAdapted
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalSpacePairBandsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalSpacePairBandsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 780000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm Tangent.Even
variable (h : s.Room w)


variable (U : (ℕ → Ω) → Op) (c : ℝ)


def translatedBands (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (v : Input) :=
  Shot.correctedBands (h.contact hj hy) (h.safe j) v.2.1 (h.jetAt v j) U c

def correctedJet (j : ℕ) (v : Input) (z : ℕ → Ω) :=
  h.tangentJet j z v - (c:ℂ) • U z

theorem translated_safe (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (v : Input)
    {z : ℕ → Ω} (hz : z ∈ h.safe j) (i k : I) :
    (h.translatedBands U c hj hy v i k).tangent z =
      Cubic.beforeMark (Readout.reference h.data) y v.2.1 (h.fixedField j)
        (h.correctedJet U c j v) z i k := by
  let a := h.contact hj hy
  let M := h.correctedJet U c j v
  have he := Shot.moving_entry a z (h.safe j) v.2.1 M i k
  rw [show -a.s = y from neg_neg _,Shot.movingColumn,Set.indicator_of_mem hz] at he
  simp only [translatedBands,Shot.correctedBands,Shot.adjustedColumn_safe _ _ _ _ _ _ _ k hz]
  refine Eq.trans he.symm ?_
  change Cubic.marked _ _ _ (Cubic.tested _ _ _ _ _ _ z) i k = _
  rw [Cubic.marked,Cubic.tested,Set.indicator_of_mem hz]
  rfl

theorem calibration_bands (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc) :
    Shot.MotionData.AtBands P U (h.contact hj hy).G c (h.records σ X j y)
      (h.translatedBands U c hj hy (forward σ w.2.1.2.1 X)) := by
  let v := forward σ w.2.1.2.1 X
  have hp := h.finite_jet hw hj v
  have hv := h.active hj hy
  let a := h.contact hj hy
  let R := h.jetAt v j
  intro i k
  have hu : Cubic.Admissible ν₀ (Cubic.readings a.a a.b.V v.2.1 (h.safe j) R (-a.s) i k) := by
    rw [show -a.s = y from neg_neg _]
    exact hv.admissible (h.safe_meas hj) hp i k
  have hw' := Shot.band_change a (h.safe j) v.2.1 R U c i k hu
  rw [show -a.s = y from neg_neg _] at hw'
  exact hw'

end Room
end Gauge
end Critical.Shield.Method.Vary
