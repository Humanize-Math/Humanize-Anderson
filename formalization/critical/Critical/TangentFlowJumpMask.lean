import Critical.TangentFlowJumpGate
import Critical.TransitEndSilent
import Critical.TransitPointSum
import Critical.TangentFlowHermitian

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalJumpMaskInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalJumpMaskTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

namespace Room
variable (h : s.Room w)

theorem jump_value (j : ℕ) (z : ℕ → Ω) :
    h.fixedField (j+1) z - h.fixedField j z = s.update j (h.mask j z) := by
  have he := h.evolve j z
  rw [h.potential,h.potential] at he
  exact sub_eq_of_eq_add' he

theorem jump_mark (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j < s.grid.k) (v : Input) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe (j+1) →
      h.tangentJet (j+1) z v - h.tangentJet j z v =
        s.update j (h.maskRate j z v (h.jet v s.surface j z)) := by
  have h₀ := (ae_restrict_iff' (h.safe_meas hj.le)).mp (h.tangentJet_eq hw hj.le v)
  have h₁ := (ae_restrict_iff' (h.safe_meas hj)).mp (h.tangentJet_eq hw hj v)
  filter_upwards [h₀,h₁] with z hz ht
  intro he
  rw [ht he,hz (Shot.later_safe h (Nat.le_succ j) he)]
  exact add_sub_cancel_left _ _

def jetAt (v : Input) (j : ℕ) (z : ℕ → Ω) := h.tangentJet j z v

local notation "a₀" => Readout.reference h.data
local notation "τ₀" => s.grid.logPoint (j+1)

def jumpInsertion (j : ℕ) (v : Input) :=
  Cubic.jumpSlot (a₀) (s.grid.logPoint (j+1)) v.2.1 (h.fixedField j) (h.fixedField (j+1))
    (h.jetAt v j) (h.jetAt v (j+1)) (h.safe j) (h.safe (j+1))

theorem records_gap (hj : j < s.grid.k) (σ : ℝ) (X : Bloc) (i k : I) :
    Cubic.gapSlot (h.records σ X (j+1) (τ₀) i k) (h.records σ X j (τ₀) i k) =
      h.jumpInsertion j (forward σ w.2.1.2.1 X) i k := by
  have h₀ := h.active hj.le (show τ₀ ∈ s.grid.arc j from
    ⟨s.grid.logPoint_mono (Nat.le_succ _),le_rfl⟩)
  have h₁ := h.active hj (show τ₀ ∈ s.grid.arc (j+1) from
    ⟨le_rfl,s.grid.logPoint_mono (Nat.le_succ _)⟩)
  exact h₀.gap_jump h₁ (Shot.later_safe h (Nat.le_succ j)) _ _ _ i k

def inWave (j : ℕ) (z : ℕ → Ω) (i : I) :=
  Cubic.wave (a₀) (h.fixedField j) (s.grid.logPoint (j+1)) z (e i)

end Room
end Gauge
end Critical.Shield.Method.Vary
