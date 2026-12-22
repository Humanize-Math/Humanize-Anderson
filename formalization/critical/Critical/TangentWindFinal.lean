import Critical.TangentWindRaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthFinalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthFinalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open TwoLoop.Return.Difference.Fourth.Wind (windPrice eight_le)

theorem wind_budget {F : ℝ} (hh : Scale t 3 F) (ht : 131073 ≤ t) (hk : windPrice ≤ t) :
    20480*(16*(2^4*windPrice*(2^4*F*(1+t^(-45:ℤ))))*t^(-45:ℤ)+t^(-127:ℤ))
        +131073*(256*t^(-45:ℤ)) ≤ 3/100 := by
  have hp := hh.pos
  have h₀ : Scale t 1 windPrice := Scale.fixed hh.big (le_trans (by norm_num) eight_le) hk
  have h₁ (n : ℤ) : Scale t n (t^n) := ⟨hh.big,by positivity,le_rfl⟩
  have h₂ : Scale t 1 (1+t^(-45:ℤ)) := by
    refine ⟨hh.big,by positivity,?_⟩
    rw [zpow_one]
    linarith only [((h₁ (-45)).widen (by decide : (-45:ℤ) ≤ -20)).le.trans
      (power_le_twentieth (by linarith only [ht])),ht]
  have h₃ : Scale t 1 ((2:ℝ)^4) :=
    Scale.fixed hh.big (by norm_num) (by linarith only [ht])
  have h₄ := ((((h₃.mul h₀).mul ((h₃.mul hh).mul h₂)).times 16
    (by norm_num) (by linarith only [ht])).mul (h₁ (-45))).add
      (h₁ (-127)) (l := -35) (by decide) (by decide)
  have h₅ := h₄.times 20480 (by norm_num) (by linarith only [ht])
  have h₆ := ((h₁ (-45)).times 256 (by norm_num) (by linarith only [ht])).times
    131073 (by norm_num) ht
  have hm := (((h₅.add h₆ (l:=-20) (by decide) (by decide)).le).trans
    (power_le_twentieth (by linarith only [ht]))).trans (by norm_num : (1:ℝ)/50 ≤ 3/100)
  linarith only [hm]

theorem Flight.matrix_final (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t)
    (hr : p.liftRows h σ t) (hj : s.grid.firstFace y < s.grid.k)
    (hh : Scale t 3 (prefactor s (c₀).S)) (ht : 131073 ≤ t) (hk : windPrice ≤ t)
    (u : MatrixData) :
    Estimate (p.pairedSymbol h hw σ (0,0,0,u)) (σ^2*(3/100*‖u‖)) := by
  have hs := f.room
  refine (r.matrix_symbol hw f hr hj u).weaken ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (wind_budget hh ht hk) (norm_nonneg u)) (sq_nonneg _))
  unfold quadExpense
  generalize t^(-45:ℤ) = l
  generalize t^(-127:ℤ) = b
  ring_nf
  field_simp
  ring
end Shot
end Gauge
end Critical.Shield.Method.Vary
