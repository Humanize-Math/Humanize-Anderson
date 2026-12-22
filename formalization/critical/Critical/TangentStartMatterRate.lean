import Critical.TangentStartMatter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchMatterRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchMatterRateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {ℓ t : ℝ}

theorem stretch_ratios {ε S : ℝ} (he : 0 < ε)
    (ht : Small t g ℓ) (hl : t/2 ≤ ℓ) (hS : (ε*ℓ)^2 = S) :
    S/ε^2 ≤ t^4 ∧ ε^2/S ≤ 4/t^2 := by
  have ht' := zero_lt_one.trans_le ht.unit
  have hh : S/ε^2 = ℓ^2 := by rw [← hS,mul_pow];field_simp
  refine ⟨hh.le.trans ((pow_le_pow_left₀ (zero_le_one.trans ht.lower)
    ht.upper 2).trans_eq (pow_mul _ 2 2).symm),?_⟩
  rw [← inv_div,hh,← one_div,div_le_div_iff₀ (by have := ht.lower;positivity)
    (by positivity)]
  linarith only [pow_le_pow_left₀ (by positivity) hl 2]

theorem stretch_rates (ht : Small t g ℓ) (ha : 0 < A) (hg : 1 ≤ A*g^2) :
    g*(t^4)^2 ≤ 1 ∧ g^2*(t^4)^3 ≤ g/t^2 ∧ 1/A ≤ g/t^2 := by
  have hp := zero_lt_one.trans_le ht.unit
  have h₀ := ht.positive
  have hh := ht.reduce (by decide : 12+2 ≤ 30)
  have he : g ≤ (t^2)⁻¹ := by
    simpa only [pow_zero,mul_one] using ht.reduce (by decide : 0+2 ≤ 30)
  refine ⟨?_,?_,?_⟩
  · rw [← pow_mul]
    simpa only [pow_zero,inv_one] using ht.reduce (by decide : 4*2+0 ≤ 30)
  · rw [sq g,← pow_mul,mul_assoc,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hh h₀.le
  · refine (show 1/A ≤ g^2 by rwa [div_le_iff₀' ha]).trans ?_
    rw [sq g,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left he h₀.le

theorem stretch_center (ht : Small t h.data.g ℓ)
    (hD : 1 ≤ R) (hx : (c₀).S/h.data.i.ε^2 ≤ t^4)
    (hJ : 2*|J| ≤ t) (hp : w ∈ Plate β J A) :
    (c₀).S*|w.2.1.1 - 1| ≤ R*(h.data.g*t^4) := by
  have hg := ht.positive
  have he := h.data.i.positive
  have hm : |w.2.1.1-1| ≤ 2*|J| * h.data.g^2/h.data.i.ε^2 := by
    rw [Room.data,(values h.pos w.2.1 h.inside).2.1,record_scale]
    exact hp.2.2.bound.le.trans (by gcongr; exact le_abs_self _)
  have hh : h.data.g*t^1 ≤ 1 := by
    simpa only [pow_zero,inv_one] using ht.reduce (by decide : 1+0 ≤ 30)
  rw [pow_one] at hh
  have hk : 2*|J| * h.data.g ≤ 1 :=
    (mul_le_mul_of_nonneg_right hJ hg.le).trans (by rw [mul_comm];exact hh)
  have hs := (c₀).positive
  calc
    _ ≤ (c₀).S*(2*|J| * h.data.g^2/h.data.i.ε^2) := mul_le_mul_of_nonneg_left hm hs.le
    _ = (2*|J| * h.data.g)*(h.data.g*((c₀).S/h.data.i.ε^2)) := by ring
    _ ≤ R*(h.data.g*t^4) := mul_le_mul (hk.trans hD)
      (mul_le_mul_of_nonneg_left hx hg.le) (by positivity) (zero_le_one.trans hD)

theorem stretch_weight (p : Fit N A θ) (hr : 0 ≤ R) (he : R*A ≤ X₀) :
    R*(root N)^4 ≤ X₀ := by
  have hh := zero_lt_one.trans p.positive
  have ht : 1 ≤ root N := Real.one_le_rpow p.positive.le (by norm_num)
  exact (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ ht (by decide : 4 ≤ 100)).trans
    ((hundred hh).le.trans p.low)) hr).trans he
end Shot
end Gauge
end Critical.Shield.Method.Vary
