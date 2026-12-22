import Critical.TangentFlowGuardReal
import Critical.TangentFlowWarmCosts
import Critical.TangentFlowJumpEstimate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalWarmColumnsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalWarmColumnsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable (h : s.Room w)
local notation "τ₀" => s.grid.logPoint (j+1)

theorem jump_clock (hj : j < s.grid.k) :
    radiusTime (τ₀) = s.grid.t (j+1) := by
  rw [radiusTime,Mesh.logPoint,min_eq_left hj,
    Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),Real.sq_sqrt (s.grid.pos _).le]

theorem common_price (hj : j < s.grid.k) {i k : I}
    (hc : Major (ν₁) (h.safe (j+1)) 1 (fun z => ‖(h.jumpInsertion j v i k).tangent z‖) L) :
    ‖Cubic.avg (ν₀) (h.commonInsertion j v i k).tangent‖ ≤ L := by
  have he : (h.commonInsertion j v i k).tangent =
      (h.safe (j+1)).indicator (h.jumpInsertion j v i k).tangent := by
    funext z
    by_cases hz : z ∈ h.safe (j+1) <;>
      simp [commonInsertion,jumpInsertion,Cubic.jumpSlot,Set.indicator,hz]
  rw [he,Cubic.avg,integral_indicator (h.safe_meas hj)]
  refine Cubic.Warm.read_bound hc.1 ((enorm_integral_le_lintegral_enorm _).trans ?_)
  have hf := hc.close
  simpa only [Nat.cast_one,eLpNorm_one_eq_lintegral_enorm] using hf

/-- Only the local responses of these two incoming columns are required,
uniformly in the plane-wave indices. No spatial moment on the unsmoothed kernel
is required. -/
theorem jump_average (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℝ} {w : Input} {s : Gauge W φ m B A} (h : s.Room w),
      (∀ᶠ u in 𝓝 w, s.Room u) → ∀ {j : ℕ} (hj : j < s.grid.k),
      2*Real.pi*Real.sqrt (s.grid.t (j+1)) ≤ 1 →
      ∀ {τ ρ : ℝ}, h.Activation (j+1) τ → 0 ≤ τ → 0 ≤ ρ → 9^4*τ ≤ ρ^4 →
      ∀ {v : Input} {L K T : ℝ},
      (∀ k, h.directCharge hj v k k L) → h.localSpeed j v (h.safe (j+1)) K →
      q.setup.M*ρ*(6*L*C+K*C^2) ≤ T →
      ∀ k, ‖Cubic.avg (ν₀) (h.commonInsertion j v k k).tangent‖ ≤
        T/radiusTime (s.grid.logPoint (j+1))*Cubic.spread (radiusTime (s.grid.logPoint (j+1))) k k := by
  obtain ⟨C,hC,hc⟩ := jump_price W φ m B
  refine ⟨C,hC,?_⟩
  intro A w s h hw j hj hπ τ ρ ha hp hr hr' v L K T hu hv ht k
  refine (h.common_price hj (hc h hw hj hπ ha hp hr hr' (hu k) hv)).trans ?_
  rw [jump_clock hj,Shot.priceAt]
  have hs := s.grid.pos (j+1)
  have he : 0 ≤ Cubic.spread (s.grid.t (j+1)) k k :=
    mul_self_nonneg _
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht hs.le) he)

end Room
end Gauge
end Critical.Shield.Method.Vary
