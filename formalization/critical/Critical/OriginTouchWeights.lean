import Critical.OriginTouchMaskCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchWeightsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchWeightsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
open Shot Outer RollingNoise.Six Outer.Residual.Touch
local notation "ν₁" => Seed.product P

variable {ℓ : ℝ}

theorem tame_weights (hs : Small (root N) g ℓ)
    (ht : 1024*C ≤ root N) (ha : |a| ≤ 2*C*(g*ℓ^2)^2)
    (hb : |b| ≤ (2+C)*(g^2)^2) :
    |a| ≤ 1 ∧ |b/(2*g^2)| ≤ 1 := by
  let t := root N
  have ht₀ := zero_lt_one.trans_le hs.unit
  have hg := hs.positive
  have h₀ : ℓ^4 ≤ t^8 :=
    (pow_le_pow_left₀ (zero_le_one.trans hs.lower) hs.upper 4).trans_eq (pow_mul t 2 4).symm
  have h₁ : g^2*t^9 ≤ 1 := by
    simpa only [pow_zero,inv_one] using hs.shrink (by decide : 9+0 ≤ 30)
  have h₂ : g^2*t^1 ≤ 1 := by
    simpa only [pow_zero,inv_one] using hs.shrink (by decide : 1+0 ≤ 30)
  have h₃ : 2*C ≤ t := by unfold t;linarith
  have h₄ : 2+C ≤ t := by unfold t;linarith only [ht,hs.big]
  constructor
  · refine ha.trans ?_
    calc
      _ = 2*C*(g^2*ℓ^4) := by ring
      _ ≤ t*(g^2*t^8) := mul_le_mul h₃ (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))
        (by positivity) ht₀.le
      _ = g^2*t^9 := by ring
      _ ≤ _ := h₁
  rw [abs_div,abs_of_pos (show 0 < 2*g^2 by positivity),div_le_iff₀ (by positivity),one_mul]
  refine hb.trans ?_
  have h₅ : (2+C)*g^2 ≤ 2 := by
    rw [pow_one,mul_comm] at h₂
    exact (mul_le_mul_of_nonneg_right h₄ (sq_nonneg g)).trans (h₂.trans one_le_two)
  rw [sq (g^2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)

theorem index_budget (p : Fit N A θ) (hs : Small (root N) g ℓ)
    (ht : 100000 ≤ root N) (hg : 1 ≤ A*g^2) (he : Real.exp (-A) ≤ root N^(-200:ℤ)) :
    2*Real.exp (-A)+9*root N^(-200:ℤ) ≤ root N*(g*ℓ^2)^4/64 := by
  let t := root N
  have hn := zero_lt_one.trans p.positive
  have ht₀ := zero_lt_one.trans_le hs.unit
  have hg₀ := hs.positive
  have h₁ : 1/2 ≤ g*t^50 := by
    apply (sq_le_sq₀ (by norm_num) (by unfold t; positivity)).mp
    unfold t
    rw [mul_pow,← pow_mul,show 50*2 = 100 by decide,hundred hn]
    linarith only [hg,mul_le_mul_of_nonneg_right p.high (sq_nonneg g)]
  have h₂ : 1/16 ≤ (g*ℓ^2)^4*t^200 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (h₁.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hg₀.le (show 1 ≤ ℓ^2 from one_le_pow₀ hs.lower)) (by unfold t;positivity))) 4
    rw [mul_pow (g*ℓ^2),← pow_mul] at hh
    exact (by norm_num : (1:ℝ)/16 = (1/2)^4).le.trans hh
  have hu : 11*t^(-200:ℤ) ≤ t*(g*ℓ^2)^4/64 := by
    rw [show (-200:ℤ) = -((200:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast,← div_eq_mul_inv,
      div_le_iff₀ (pow_pos ht₀ _)]
    have hh := mul_le_mul (by exact ht : (100000:ℝ) ≤ t) h₂ (by norm_num) ht₀.le
    linarith only [hh]
  unfold t at hu
  linarith only [hu,he]
end Gauge
end Critical.Shield.Method.Vary
