import PaperAlignment.InitialRows
import PaperAlignment.InitialMeasured

/-! The three small errors applied simultaneously to every direction.
Subtract the pure length response from the matrix before estimating. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance initTrialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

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



namespace Shooting


def trialRows (T : Readings MatrixData) (a b g ε : ℝ) : Prop :=
  ∀ (l μ t : ℝ) (u : MatrixData),
    let v : Velocity MatrixData := (l,l*a+μ,l*b+g*t,u)
    let P := |μ|+|t|+‖u‖
    |T.m 0 v + μ| ≤ ε*P ∧
    |T.b 0 v - g*t| ≤ ε*g*|t| + 24*g^2*(|μ|+‖u‖) ∧
    ‖T.z 0 v - l • T.z 0 (1,a,b,0) - u‖ ≤ ε*P

theorem trial_rows {ε : ℝ} (hm : T.m 0 (1,a,b,0) = 0) (hv : T.b 0 (1,a,b,0) = 0)
    (hs : Partials (T.m 0) (T.b 0) 24 g ε)
    (h₁ : ‖T.z 0 (0,1,0,0)‖ ≤ ε) (h₂ : ‖T.z 0 (0,0,g,0)‖ ≤ ε)
    (h₃ : ∀ u, ‖T.z 0 (0,0,0,u) - u‖ ≤ ε*‖u‖) :
    trialRows T a b g ε := by
  intro l μ t u v P
  have hm' := hs.initial_mass hm l (μ,t,u)
  have hv' := hs.initial_variance hv l (μ,t,u)
  simp only [Tangent.expense,abs_norm] at hm' hv'
  refine ⟨hm',hv',?_⟩
  have h : v = l • ((1,a,b,0) : Velocity MatrixData) +
      μ • ((0,1,0,0) : Velocity MatrixData) +
      t • ((0,0,g,0) : Velocity MatrixData) + (0,0,0,u) := by
    simp [v,Prod.smul_mk,mul_comm]
  rw [h,map_add,map_add,map_add,map_smul,map_smul,map_smul]
  rw [show ∀ x y z w : MatrixData, x+y+z+w-x-u = y+z+(w-u) from by intros; abel]
  rw [show ε*P = |μ| *ε+|t| *ε+ε*‖u‖ by unfold P; ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (h₃ u))
  · rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg μ))
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg t))


end Shooting
end Critical.Shield.Method.Vary
