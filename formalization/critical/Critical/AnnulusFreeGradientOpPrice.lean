import Critical.AnnulusFreeGradientOpNorm
import Critical.AnnulusFreeGradientOpCut
import Critical.AnnulusFreeGradientResolve

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradOpPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot

def layerHeat (s : Gauge W φ m B A) (i : ℕ) :=
  Spatial.Gate.kernelPrice (s.grid.t (i+1)/(⌊A⌋₊:ℝ)^2)

theorem layer_update_energy (s : Gauge W φ m B A) (i : ℕ) (Q : C(UnitTorus,ℝ)) :
    ‖s.update i Q‖ ≤ priceAt s i * layerHeat s i * Spatial.Gate.energy Q := by
  let T := gradientHeat s i
  have hσ := s.grid.pos (i+1)
  have hn := s.rolling_good.2.1.1
  have hc : 0 ≤ layerHeat s i := kernelPrice_nn _
  have hp : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg hσ.le
  have he := energy_nn Q
  have hV : ‖ContinuousLinearMap.adjoint T‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (Screen.CutHeat.of_radius (div_pos hσ (sq_pos_of_pos hn))
      (show 0 < Real.sqrt (s.grid.t (i+1))/20 by positivity)
      (χ_measurable _) (χ_range _) (χ_inner hσ)).contract
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro u
  change ‖((priceAt s i:ℝ):ℂ) • T.adjoint (perturbing Q (T u))‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hp]
  have hv := T.adjoint.le_of_opNorm_le hV (perturbing Q (T u))
  rw [one_mul] at hv
  have hw := hv.trans (perturb_bound Q (mul_nonneg hc (norm_nonneg _)) (heat_price hσ hn u))
  exact (mul_le_mul_of_nonneg_left hw hp).trans_eq (by ring)

end Room
end Gauge
end Critical.Shield.Method.Vary
