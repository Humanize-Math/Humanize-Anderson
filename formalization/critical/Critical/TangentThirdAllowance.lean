import Critical.TangentThirdFour

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthCubicAllowanceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthCubicAllowanceTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open Tangent.Cubic (System Slot Price charge)

variable {α ℓ : ℝ}

theorem cubic_power (ht : 1 ≤ t) (hg : 0 < g) (ho : 1 ≤ 2*g*t^50)
    (k n m : ℕ) (hk : k*50+n ≤ m) :
    t^(-((m:ℕ):ℤ)) ≤ 2^k*g^k*(t^n)⁻¹ := by
  have hh := one_le_pow₀ (n:=k) ho
  have hp := zero_lt_one.trans_le ht
  rw [zpow_neg,zpow_natCast]
  rw [mul_pow,mul_pow,← pow_mul,mul_comm 50] at hh
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (le_mul_of_one_le_left (by positivity) hh).trans ?_
  rw [mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hk) (by positivity)

theorem cubic_fee (ht : 1 ≤ t) (hg : 0 < g) (ho : 1 ≤ 2*g*t^50) :
    t^(-202:ℤ) ≤ 16*(g^4/t^2) := by
  simpa only [show (2:ℝ)^4 = 16 by norm_num,div_eq_mul_inv,mul_assoc]
    using cubic_power ht hg ho 4 2 202 (by decide)

theorem cubic_mass (ht : 64 ≤ t) (he : Real.exp (-A) ≤ t^(-240:ℤ)) :
    thirdMassCost t A ≤ t^(-160:ℤ) := by
  have h₀ : 1 ≤ t := by linarith only [ht]
  have hp := zero_lt_one.trans_le h₀
  have h₁ := zpow_le_zpow_right₀ h₀ (by decide : (-240:ℤ) ≤ -161)
  have hc : t^(-160:ℤ) = t*t^(-161:ℤ) := by
    conv_rhs => lhs;rw [← zpow_one t]
    rw [← zpow_add₀ hp.ne']
    rfl
  rw [hc,thirdMassCost]
  linarith only [he,h₁,mul_le_mul_of_nonneg_right ht (show 0 ≤ t^(-161:ℤ) by positivity),
    show 0 ≤ t^(-161:ℤ) by positivity]

theorem cubic_noise (ht : 64 ≤ t) (hg : 0 < g) (ho : 1 ≤ 2*g*t^50)
    (he : Real.exp (-A) ≤ t^(-240:ℤ)) :
    thirdNoiseCost t A g ≤ 40*g^4 := by
  have h₀ : 1 ≤ t := by linarith only [ht]
  have hp := zero_lt_one.trans_le h₀
  have h₁ := zpow_le_zpow_right₀ h₀ (by decide : (-240:ℤ) ≤ -204)
  have h₂ : t^(-203:ℤ) = t*t^(-204:ℤ) := by
    conv_rhs => lhs;rw [← zpow_one t]
    rw [← zpow_add₀ hp.ne']
    rfl
  have h₃ : t^(-203:ℤ) ≤ 16*g^4 := by
    simpa only [pow_zero,inv_one,mul_one,show (2:ℝ)^4=16 by norm_num] using cubic_power h₀ hg ho 4 0 203 (by decide)
  rw [h₂] at h₃
  unfold thirdNoiseCost
  linarith only [he,h₁,h₃,mul_le_mul_of_nonneg_right ht (show 0 ≤ t^(-204:ℤ) by positivity),
    show 0 ≤ t^(-204:ℤ) by positivity]

theorem cubic_length (d : JetSplit φ) (ht : 64 ≤ t) (hg : 0 < g)
    (ho : 1 ≤ 2*g*t^50) (he : Real.exp (-A) ≤ t^(-240:ℤ))
    (hd : |d.a| + |d.b| + 2 ≤ t) :
    thirdLogCost t A g d ≤ (16+96*logCost d)*(g^4/t^2) := by
  have h₀ : 1 ≤ t := by linarith only [ht]
  have hp := zero_lt_one.trans_le h₀
  have h₁ := zpow_le_zpow_right₀ h₀ (by decide : (-240:ℤ) ≤ -204)
  have h₂ : t^(-203:ℤ) = t*t^(-204:ℤ) := by
    conv_rhs => lhs;rw [← zpow_one t]
    rw [← zpow_add₀ hp.ne']
    rfl
  have h₃ := (zpow_le_zpow_right₀ h₀ (by decide : (-203:ℤ) ≤ -202)).trans
    (cubic_fee h₀ hg ho)
  rw [h₂] at h₃
  unfold thirdLogCost
  linarith only [he,h₁,h₃,mul_le_mul_of_nonneg_right hd (show 0 ≤ t^(-204:ℤ) by positivity)]
end Shot
end Gauge
end Critical.Shield.Method.Vary
