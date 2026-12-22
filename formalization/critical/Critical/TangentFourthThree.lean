import Critical.TangentFourthMass

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthThreeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthThreeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


local notation "Bloc" => Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open TwoLoop.Return.Difference
open TwoLoop.Return.Difference.Fourth (even Estimate)

theorem power_le_twentieth (h : 50 ≤ t) : t^(-20:ℤ) ≤ 1/50 := by
  rw [show (-20:ℤ) = -((20:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast,← one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  exact h.trans (le_self_pow₀ (by linarith only [h]) (by decide))

theorem time_cheap {a b : ℝ} (ht : 2 ≤ t)
    (hu : 20480*(|a|+|b|+1) ≤ t) :
    20480*(|a|+|b|+1)*t^(-127:ℤ) ≤ t^(-104:ℤ) := by
  have hp := zero_lt_two.trans_le ht
  have hh : Scale t (-127) (t^(-127:ℤ)) := ⟨ht,by positivity,le_rfl⟩
  have hf := (hh.times _ (by positivity) hu).widen (by decide : (-127:ℤ)+1 ≤ -104)
  simpa only [mul_comm] using hf.le

theorem mass_cheap (ht : 40960 ≤ t) :
    20480*(2*(16*t^(-45:ℤ))+16*t^(-45:ℤ)*t^(-45:ℤ)+t^(-127:ℤ)) ≤ t^(-20:ℤ) := by
  have hp : 2 ≤ t := by linarith only [ht]
  have hx := zero_lt_two.trans_le hp
  have hh (n : ℤ) : Scale t n (t^n) := ⟨hp,by positivity,le_rfl⟩
  have hf := (hh (-45)).times 16 (by norm_num) (by linarith only [ht])
  have he := ((hf.times 2 (by norm_num) hp).add (hf.mul (hh (-45)))
    (l := -42) (by decide) (by decide)).add (hh (-127)) (l := -41) (by decide) (by decide)
  exact ((he.times 20480 (by norm_num) (by linarith only [ht])).widen (by decide)).le

theorem noise_cheap (ht : 40960 ≤ t) (hg : 0 < g) (ho : Scale t (-49) g)
    (hu : 1 ≤ 2*g*t^50) (hc : 0 ≤ b) (hb : b ≤ t) :
    (2*g)⁻¹*(40960*t^(-127:ℤ)+2*g^2*b) ≤ 1/50 := by
  have hx := ho.pos
  have hi : Scale t 50 ((2*g)⁻¹) := by
    refine ⟨ho.big,by positivity,?_⟩
    rw [show (50:ℤ) = ((50:ℕ):ℤ) by rfl,zpow_natCast,inv_le_iff_one_le_mul₀ (by positivity)]
    exact hu.trans_eq (mul_comm _ _)
  have hh : Scale t (-127) (t^(-127:ℤ)) := ⟨ho.big,by positivity,le_rfl⟩
  have hf := (hh.times 40960 (by norm_num) ht).add
    ((ho.sq.times 2 (by norm_num) ho.big).mul (Scale.fixed ho.big hc hb)) (l := -95)
      (by decide) (by decide)
  exact ((hi.mul hf).widen (by decide : (50:ℤ)+ -95 ≤ -20)).le.trans
    (power_le_twentieth (by linarith only [ht]))

end Shot
end Gauge
end Critical.Shield.Method.Vary
