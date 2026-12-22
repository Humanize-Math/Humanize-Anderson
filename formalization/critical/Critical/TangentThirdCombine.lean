import Critical.TangentThirdAllowance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthCubicRetentionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthCubicRetentionTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem cubic_charge_mass (ht : 64 ≤ t) (he : Real.exp (-A) ≤ t^(-240:ℤ))
    (hs : Small t g ℓ) (ho : 1 ≤ 2*g*t^50) (hC : 2*C+2 ≤ t)
    (ha : |a| ≤ 2*C*(g*ℓ^2)^2) :
    |a| * thirdMassCost t A ≤ 4*(g^4/t^2) := by
  have hp := zero_lt_one.trans_le hs.unit
  have hg := hs.positive
  have hl := zero_lt_one.trans_le hs.lower
  have hh : |a| ≤ g^2*t^9 := by
    refine ha.trans ?_
    have h₀ : 2*C ≤ t := by linarith only [hC]
    have h₁ : ℓ^2 ≤ (t^2)^2 := pow_le_pow_left₀ hl.le hs.upper _
    exact (mul_le_mul h₀ (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left h₁ hg.le) 2) (sq_nonneg _) hp.le).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (cubic_mass ht he) (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_)
  rw [mul_assoc,← zpow_natCast t 9,← zpow_add₀ hp.ne']
  have hd := (zpow_le_zpow_right₀ hs.unit (by decide : (↑(9:ℕ):ℤ) + -160 ≤ -102)).trans
    (cubic_power hs.unit hg ho 2 2 102 (by decide))
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq (by ring)

theorem cubic_charge_noise (ht : 64 ≤ t)
    (hs : Small t g ℓ) (hc : 0 ≤ C) (hC : 2*C+2 ≤ t)
    (hb : |b| ≤ (2+C)*(g^2)^2) :
    |b/g| * (20*g^3) ≤ g^4/t^2 := by
  have hp := zero_lt_one.trans_le hs.unit
  have hg := hs.positive
  rw [abs_div,abs_of_pos hg]
  have hh : |b| ≤ t*(g^2)^2 :=
    hb.trans (mul_le_mul_of_nonneg_right (by linarith only [hc,hC]) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh hg.le)
    (by positivity : 0 ≤ 20*g^3)).trans ?_
  have h₁ : 20*t^3 ≤ t^60 := by
    refine le_trans (b:=t*t^3) (mul_le_mul_of_nonneg_right
      (by linarith only [ht]) (by positivity)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hs.unit (by decide)
  have h₂ : g^2*(20*t^3) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
    simpa only [one_pow,mul_pow,← pow_mul] using
      pow_le_pow_left₀ (by positivity) hs.rate 2
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left
    (by positivity : 0 ≤ g^4/t^2) h₂)
  field_simp
  ring

theorem cubic_match (d : JetSplit φ) (ht : 64 ≤ t)
    (he : Real.exp (-A) ≤ t^(-240:ℤ)) (hd : |d.a| + |d.b| + 2 ≤ t)
    (hs : Small t g ℓ) (ho : 1 ≤ 2*g*t^50) (hc : 0 ≤ C) (hC : 2*C+2 ≤ t)
    (ha : |a| ≤ 2*C*(g*ℓ^2)^2) (hb : |b| ≤ (2+C)*(g^2)^2)
    (hα : 21+96*logCost d ≤ α) :
    thirdLogCost t A g d + |a| * thirdMassCost t A + |b/g| * (20*g^3) ≤
      α*g^3*(g*(t^2)⁻¹) := by
  have hh := cubic_length d ht hs.positive ho he hd
  have hm := cubic_charge_mass ht he hs ho hC ha
  have hn := cubic_charge_noise ht hs hc hC hb
  have hp := mul_le_mul_of_nonneg_right hα (show 0 ≤ g^4/t^2 by positivity)
  refine le_trans ?_ (hp.trans_eq (by ring))
  linarith only [hh,hm,hn]
end Shot
end Gauge
end Critical.Shield.Method.Vary
