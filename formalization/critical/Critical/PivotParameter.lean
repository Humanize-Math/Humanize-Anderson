import Critical.PivotKinetic
import Critical.PivotLinear

/-! A common linear version of the parameter derivative for each
stage. No differentiability or agreement with a directional limit
is asserted outside the safe sample set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotParameterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}


namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Room
variable (h : s.Room w)

def tangentJet (j : ℕ) (z : ℕ → Ω) : Input →ₗ[ℝ] UnitTorusOperator :=
  onBasis (Module.finBasis ℝ Input) (fun v => h.jet v s.surface j) z

theorem tangentJet_eq (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k) (v : Input) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe j), h.tangentJet j z v = h.jet v s.surface j z := by
  have he : StrictLimits ((ν₀).restrict (h.safe j)) (s.potentialAt j) w
      (fun v => h.jet v s.surface j) :=
    fun d => path_differential d hw s.surface_coupled hj
      ((ae_restrict_mem (h.safe_meas hj)).mono fun _ hz => h.safe_good hz)
  exact he.linear _ v

end Room
namespace Shot
variable (p : s.Shot y) (h : s.Room w)
local notation "k₀" => s.grid.firstFace y
local notation "c₀" => h.contact p.bound p.arc

def tangentMap (z : ℕ → Ω) : Input →ₗ[ℝ] UnitTorusOperator where
  toFun v := sandwich (c₀) z v.2.1 (h.tangentJet (k₀) z v)
  map_add' u v := by
    have hh := sandwich_shift (c₀) z u.2.1 v.2.1 1
      (h.tangentJet (k₀) z u) (h.tangentJet (k₀) z v)
    simp only [one_smul] at hh
    rw [map_add]
    exact hh
  map_smul' t v := by
    let D := h.tangentJet (k₀) z v
    have hh := sandwich_shift (c₀) z (0:State) v.2.1 t 0 D
    have hz := sandwich_shift (c₀) z (0:State) 0 1 0 0
    simp only [one_smul,add_zero] at hz
    have h₀ := add_left_cancel ((add_zero (sandwich (c₀) z 0 0)).trans hz)
    rw [zero_add,zero_add,← h₀,zero_add] at hh
    rw [map_smul]
    exact hh

theorem tangentMap_eq (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe (k₀)), p.tangentMap h z v =
      p.terminal h v (h.jet v s.surface (k₀)) z := by
  filter_upwards [h.tangentJet_eq hw p.bound v] with z hz
  exact congrArg (sandwich (c₀) z v.2.1) hz

end Shot
end Gauge
end Critical.Shield.Method.Vary
