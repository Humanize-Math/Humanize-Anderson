import Critical.TangentFlowSpacePairInsert
import Critical.TangentFlowSpacePairBudget
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalSpacePairJoinInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalSpacePairJoinTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Outer.Block Outer.Start Metric Tangent.Even
local notation "ν₁" => Seed.product P

namespace Room


variable (h : s.Room w) (U V : (ℕ → Ω) → Op) (c : ℝ)

local notation "τ₀" => s.grid.logPoint (j+1)

theorem pulse_join (hj : j < s.grid.k) (σ : ℝ) (X : Bloc) (k : I)
    {D Y : ℝ} (hd : 0 ≤ D)
    (hl : Major (ν₁) (h.safe (j+1)) 1 (fun z => ‖(h.rotatedBand U V c hj σ X k k).tangent z‖)
      (Shot.priceAt s j*ρ*(K*Cubic.spread (s.grid.t (j+1)) k k)))
    (hr : Capped ν₀ 1 ((h.safe (j+1))ᶜ.indicator (h.rotatedBand U V c hj σ X k k).tangent)
      (D*Cubic.spread (radiusTime (τ₀)) k k))
    (ht : q.setup.M*ρ*K+D ≤ Y) :
    Capped ν₀ 1 (h.rotatedBand U V c hj σ X k k).tangent
      (Y/radiusTime (τ₀) * Cubic.spread (radiusTime (τ₀)) k k) := by
  let f := (h.rotatedBand U V c hj σ X k k).tangent
  let S := h.safe (j+1)
  have he : Capped ν₀ 1 (S.indicator f)
      (Shot.priceAt s j*ρ*(K*Cubic.spread (s.grid.t (j+1)) k k)) := by
    obtain ⟨hl',u,hu,hv,hn,hh⟩ := hl
    refine ⟨u,⟨hl',hu,hv⟩,?_⟩
    filter_upwards [(ae_restrict_iff' (h.safe_meas hj)).mp hh] with z hz
    by_cases h' : z ∈ S
    · rw [Set.indicator_of_mem h']; exact hz h'
    rw [Set.indicator_of_not_mem h',norm_zero]
    exact hn z
  refine (he.split hr (v:=f) (by decide) (.of_forall fun z => ?_)).mono ?_
  · by_cases hz : z ∈ h.safe (j+1) <;> simp [S,f,Set.indicator,hz]
  rw [jump_clock hj,Shot.priceAt]
  have hs := s.grid.pos (j+1)
  have hh : 0 ≤ Cubic.spread (s.grid.t (j+1)) k k := mul_self_nonneg _
  have hu : q.setup.M*ρ*K+D*s.grid.t (j+1) ≤ Y :=
    (add_le_add le_rfl (mul_le_of_le_one_right hd (s.grid.unit _ hj))).trans ht
  exact le_trans (le_of_eq (by field_simp;ring))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu hs.le) hh)

end Room
end Gauge
end Critical.Shield.Method.Vary
