import Critical.TangentFlowSensor
import Critical.TangentFlowJumpPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalJumpSensorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalJumpSensorTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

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

open Outer.Start Metric Function
local notation "ν₁" => Seed.product P

private theorem major_restrict {u : (ℕ → Ω) → ℝ} (hE : MeasurableSet E)
    (hu : ∀ z, 0 ≤ u z) (hm : AEStronglyMeasurable u ((ν₀).restrict E)) {p : ℕ}
    (hC : 0 ≤ C) (he : eLpNorm u p ((ν₀).restrict E) ≤ ENNReal.ofReal C) :
    Major (ν₁) E p u C := by
  refine ⟨hC,E.indicator u,(aestronglyMeasurable_indicator_iff hE).mpr hm,?_,
    Set.indicator_nonneg (fun z _ => hu z),?_⟩
  · rwa [eLpNorm_indicator_eq_eLpNorm_restrict hE]
  exact (ae_restrict_iff' hE).mpr (.of_forall fun z hz => (Set.indicator_of_mem hz u).ge)

namespace Room
local notation "r" => Real.sqrt (s.grid.t (j+1))

theorem jump_speed_local (h : s.Room w) (hj : j < s.grid.k) (v : Input)
    (hE : MeasurableSet E) (hL : 0 ≤ L)
    (F : (ℕ → Ω) → UnitTorus → ℝ) (hm : Measurable (uncurry F)) (hf : ∀ z y, 0 ≤ F z y)
    (hb : ∀ z, ∃ d : ℝ, ∀ y, F z y ≤ d)
    (he : ∀ y, eLpNorm (fun z => F z y) (2:ℕ) ((ν₀).restrict E) ≤ ENNReal.ofReal L)
    (hu : ∀ᵐ z ∂(ν₀).restrict E, ∀ a, h.mask j z a ≠ 0 →
        ∀ y, dist y a ≤ (r) → ‖h.vectorRate j z v (h.jet v s.surface j z) y‖ ≤ F z y) :
    h.localSpeed j v E (responseGain m * m.d.squareConstant * 8^4 * L) := by
  intro x
  obtain ⟨d,hd,h₀,h₁,h₂⟩ := h.mask_local_moment hj v (h.jet v s.surface j)
    (E:=E) (by decide : 0 < 2) hL (by norm_num : (0:ℝ) ≤ 2) F hm hf hb he x
    (hu.mono fun _ hz a _ => hz a)
  refine ⟨d,hd,major_restrict hE hd h₀ ?_ ?_,fun z y hy => h₂ z y hy⟩
  · have := responseGain_nonneg m
    have := m.d.squareConstant_nonneg
    positivity
  · rwa [show (8:ℝ) = 2*(2+2) by norm_num]

end Room
end Gauge
end Critical.Shield.Method.Vary
