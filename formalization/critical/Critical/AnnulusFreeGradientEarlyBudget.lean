import Critical.AnnulusFreeGradientLayerBudget
import Critical.AnnulusFreeGradientSeedCharge
import Critical.SpatialFourthUnits

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradEarlyBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Shot Screen.CutHeat

theorem early_upper (h : s.Room w)
    (hi : i < s.grid.k)
    (hh : 1/s.startTime ≤ Real.exp (6*A))
    (hl : ‖(h.channels 0 0).lift‖ ≤ amplitudeRate φ m A) (hL : sizeRate φ + sizeRate m.d.φ ≤ A)
    (hR : responseGain m ≤ A) (hk : 0 < κ)
    (hκ : 2*κ*m.C ≤ 1) (ha : 8*κ ≤ A) {ξ : ℝ} (hξ : 22 ≤ ξ) :
    earlyError s κ (Real.exp (-ξ*A)) * ‖(h.channels 0 0).lift‖ ≤ s.grid.t (i+1) := by
  have he : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hs := s.grid.pos (i+1)
  have ht := (one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ hi)).trans hh
  have hv := (div_le_iff₀ hs).mp ht
  have hg := responseGain_nonneg m
  have hl' : ‖(h.channels 0 0).lift‖ ≤ Real.exp A * Real.exp (6*A) :=
    hl.trans (mul_le_mul_of_nonneg_right (hL.trans he) (Real.exp_pos _).le)
  have hu : Real.exp (-(6*A)) ≤ s.grid.t (i+1) := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact hv
  refine le_trans ?_ hu
  unfold earlyError
  refine (mul_le_mul (mul_le_mul (hR.trans he)
    (mul_le_mul_of_nonneg_right (range_upper s hk hκ ha).2 (Real.exp_pos (-ξ*A)).le)
    (by positivity) (Real.exp_pos _).le) hl' (norm_nonneg (h.channels 0 0).lift) (by positivity)).trans ?_
  simp only [←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hξ s.pos.le,s.pos]

end Room
end Gauge
end Critical.Shield.Method.Vary
