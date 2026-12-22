import Critical.TransitPointJet
import Critical.TangentFlowJumpBall
import Critical.AnnulusEvenCore
import Critical.TangentFlowPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalGuardJetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalGuardJetTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Tangent.Even
local notation "Q₀" => Real.exp A

theorem velocity_core (h : s.Room w) (ha : s.Account (Real.exp (2*A)))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k) (v : Input) :
    Even.Bound ((ν₀).restrict (h.safe j)) 2 (fun z => h.tangentJet j z v)
      (Real.exp ((historyExponent m+14)*A)*‖v‖) := by
  have he : StrictLimits ((ν₀).restrict (h.safe j)) (s.potentialAt j) w
      (fun v => h.jet v s.surface j) :=
    fun d => path_differential d hw s.surface_coupled hj
      ((ae_restrict_mem (h.safe_meas hj)).mono fun _ hz => h.safe_good hz)
  have hc := he.second_bound (Shot.secant_bound ha hw hj) v
  have ht := h.tangentJet_eq hw hj v
  refine Bound.of_moment (by decide) (by positivity) (h.finite_jet hw hj v).1 ?_ ?_
  · exact (h.jet_square hw hj v).congr (ht.mono fun _ hz => by dsimp only; rw [hz])
  rw [integral_congr_ae (g := fun z => ‖h.jet v s.surface j z‖^2)
    (ht.mono fun _ hz => by dsimp only; rw [hz])]
  refine hc.trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  ring_nf

theorem velocity_trial (h : s.Room w) (ha : s.Account (Real.exp (2*A)))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hv : ‖v‖ ≤ Real.exp (13*A)*L) :
    Even.Bound ν₀ 2 ((h.safe j).indicator (fun z => h.tangentJet j z v))
      (Real.exp ((historyExponent m+27)*A)*L) := by
  refine ((h.velocity_core ha hw hj v).indicator (h.safe_meas hj)).mono ?_
  exact (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans_eq (by
    rw [← mul_assoc,← Real.exp_add];ring_nf)

end Room
end Gauge
end Critical.Shield.Method.Vary
