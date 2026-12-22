import Critical.OriginTouchMask

import Critical.OriginTouchReceipt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchMixtureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchMixtureTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

local notation "ν₁" => Seed.product P
variable {M₀ M₁ M₂ : ℝ}

theorem mixture_price (ha : |a| ≤ 1) (hb : |b/(2*h.data.g^2)| ≤ 1)
    (hx : 0 ≤ M) (hx' : M₀ + M₁ + M₂ ≤ 9*M)
    (h₁ : modeCost (ν₁) (p.velocityMode h lengthMove) (3*M))
    (h₂ : modeCost (ν₁) (p.velocityMode h (scalarMove σ)) (3*M))
    (h₃ : modeCost (ν₁) (p.velocityMode h (noiseMove w)) (3*M))
    (h₄ : Paid (ν₁) (fun z => σ^2*p.velocityMode h lengthMove z) M₀)
    (h₅ : Paid (ν₁) (fun z => σ^2*p.velocityMode h (scalarMove σ) z) M₁)
    (h₆ : Paid (ν₁) (fun z => σ^2*p.velocityMode h (noiseMove w) z) M₂) :
    Receipt (ν₁) (σ^2) (9*M) (fun z => -(p.mixture h σ a b z:ℂ)) := by
  let r := b/(2*h.data.g^2)
  have hc : modeCost (ν₁) (p.mixture h σ a b) (9*M) :=
    ((h₁.add (h₂.mul a)).add (h₃.mul r)).relax (by
      have hh : |r| ≤ 1 := hb
      nlinarith only [mul_le_mul_of_nonneg_right ha hx,mul_le_mul_of_nonneg_right hh hx])
  have hd : Paid (ν₁) (fun z => σ^2*|p.mixture h σ a b z|) (9*M) := by
    refine (((h₄.combine h₅ (X:=fun z => σ^2*p.velocityMode h lengthMove z + a*(σ^2*p.velocityMode h (scalarMove σ) z)) ?_).combine h₆ ?_).raise hx')
    · filter_upwards with z
      exact (abs_add_le _ _).trans (add_le_add le_rfl
        ((abs_mul a _).le.trans (mul_le_of_le_one_left (abs_nonneg _) ha)))
    · filter_upwards with z
      rw [abs_mul,abs_abs,← abs_mul,mixture,mul_add,mul_add,mul_left_comm _ a,
        mul_left_comm _ (b/(2*h.data.g^2))]
      exact (abs_add_le _ _).trans (add_le_add le_rfl
        ((abs_mul _ _).le.trans (mul_le_of_le_one_left (abs_nonneg _) hb)))
  have he : modeCost (ν₁) (fun z => (-1:ℝ)*p.mixture h σ a b z) (9*M) :=
    (hc.mul (-1)).relax (by norm_num)
  simp_rw [neg_one_mul] at he
  simp_rw [← Complex.ofReal_neg]
  refine Receipt.real he ?_
  simpa only [integral_const_mul,abs_neg] using (le_abs_self _).trans hd.integral
end Shot
end Gauge
end Critical.Shield.Method.Vary
