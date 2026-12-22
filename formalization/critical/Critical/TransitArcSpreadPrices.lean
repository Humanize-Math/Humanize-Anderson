import Critical.TransitArcSpreadProduct
import Critical.TransitArcSpreadHeat
import Critical.TransitArcShapeValue

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSpreadPricesSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Shield.Alarm.Mass ProbabilityTheory
variable [IsProbabilityMeasure μ] {G : Ω → Op} {X Y : Ω → ℝ}
  {σ ρ : ℝ}

open Seed Shield.Alarm
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {b : Seed.Cover w} {F G₁ : Ω → E₀}

variable {G₂ F₁ : Ω → E₀} {D₀ : ℝ} {ν : ProbabilityMeasure Ω}
local notation "μ₀" => (ν : Measure Ω)

open RealAxis
variable {η Z K : ℝ} {a₀ : HeatSymbol} {b₀ : Seed.Cover (Real.sqrt t)}

structure LegPrices (K D κ Z : ℝ) : Prop where
  size : 1 ≤ K
  width : 0 < D
  decay : 0 < κ
  budget : (128*K^2)^2*clusterCost D κ ≤ Z^2

theorem LegPrices.bound (h : LegPrices K D₀ κ Z) (ht : 0 < t)
    (hg : Legs ν b₀ F G₁ A B D₀ κ)
    (he : 2*|p/t| *A*B ≤ 128*K^2*q) (hr : q*Z ≤ ρ) (hq : 0 ≤ q) (hz : 0 ≤ Z) :
    SplitBound μ₀ b₀ p F G₁ ρ := by
  refine hg.split h.width h.decay ?_
  rw [Real.sq_sqrt ht.le]
  have hc : 0 ≤ clusterCost D₀ κ := by
    have hh := packing_nonneg κ
    unfold clusterCost
    positivity
  obtain ⟨ha,hb⟩ := hg.positive
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) hc).trans ?_
  rw [mul_pow,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h.budget (sq_nonneg _)).trans
    ((le_of_eq (by rw [mul_pow,mul_comm]) : Z^2*q^2 ≤ (q*Z)^2).trans
      (pow_le_pow_left₀ (by positivity) hr 2))

theorem leg_plain (ht : 0 < t) (hk : 1 ≤ K) (hp : 0 < p) (hu : t*p ≤ 2)
    (hq : 0 ≤ q) : 2*|p/t| *(16*t)*(t*K*q) ≤ 128*K^2*q := by
  have hh := zero_lt_one.trans_le hk
  rw [abs_of_pos (div_pos hp ht),show 2*(p/t)*(16*t)*(t*K*q) = 32*(t*p)*K*q by
    field_simp; ring]
  refine mul_le_mul_of_nonneg_right ?_ hq
  have he := mul_le_mul_of_nonneg_right hu hh.le
  nlinarith only [he,hh,mul_le_mul_of_nonneg_right hk hh.le]

theorem leg_marked (ht : 0 < t) (hk : 1 ≤ K) (hp : 0 < p) (hu : t*p ≤ 2)
    (hq : 0 ≤ q) : 2*|p^2/t| *(16*t)*(t^2*K*q) ≤ 128*K^2*q := by
  have hh := zero_lt_one.trans_le hk
  rw [abs_of_pos (by positivity : 0 < p^2/t),
    show 2*(p^2/t)*(16*t)*(t^2*K*q) = 32*(t*p)^2*K*q by field_simp; ring]
  refine mul_le_mul_of_nonneg_right ?_ hq
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2) hh.le
  nlinarith only [he,mul_le_mul_of_nonneg_right hk hh.le]

theorem leg_product (ht : 0 < t) (hk : 1 ≤ K) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hp : |p| ≤ 2) :
    2*|p/t| *(t*K*A)*(K*C*B) ≤ 128*K^2*(C*A*B) := by
  have hh := zero_lt_one.trans_le hk
  rw [abs_div,abs_of_pos ht,show 2*(|p|/t)*(t*K*A)*(K*C*B) =
      2*|p| * (K^2*(C*A*B)) by field_simp; ring, mul_assoc (128:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity)

end Critical.LinearFlow.Meter
