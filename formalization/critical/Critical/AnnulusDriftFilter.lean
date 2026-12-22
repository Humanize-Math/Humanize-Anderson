import Critical.AnnulusDriftSplit
import Critical.TransitHeatBoost


noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance annularDriftFilterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}


local notation "Op" => UnitTorusOperator
variable {T : Op}


open Trajectory.FirstContact RealAxis
variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β)
local notation "H" => UnitTorusL2



open Shield.Method.Vary.Gauge.Shot
local notation "State" => Trajectory.Body
variable (z : Y)
local notation "X" => UnitTorus × UnitTorus

open Backheat

variable {τ : ℝ} (hτ : 0 < τ)
local notation "H" => torusFourierHeat (L := 1) τ hτ.le

theorem heat_green (u : UnitTorusL2) : H (a.a.shortGreen a.s u) = a.a.shortGreen a.s (H u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [torusFourierHeat_repr,HeatSymbol.shortGreen,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,torusFourierHeat_repr,mul_left_comm]

theorem heat_inj : Function.Injective H := by
  intro u v he
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have hh := congrArg (fun w => (torusOperatorFourierBasis 1).repr w k) he
  simp only [torusFourierHeat_repr] at hh
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hh

def strip (a : Contact Y β) (h : 2*τ ≤ a.S/8) : Op :=
  torusFourierHeat (a.S/8-2*τ) (sub_nonneg.mpr h) * Backheat.boost a.a a.positive

theorem strip_norm (h : 2*τ ≤ a.S/8) : ‖strip a h‖ ≤ 2/a.S :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (torusFourierHeat_norm_le _ _)).trans (Backheat.boost_norm a.a a.positive))

theorem strip_heat (h : 2*τ ≤ a.S/8) (u : UnitTorusL2) :
    H (strip a h (H u)) = a.a.L a.s u := by
  have hc : Backheat.boost a.a a.positive (H u) = H (Backheat.boost a.a a.positive u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [torusFourierHeat_repr,Backheat.boost,torusFourierMultiplier_repr,
      torusFourierMultiplier_repr,torusFourierHeat_repr,mul_left_comm]
  unfold strip
  rw [ContinuousLinearMap.mul_apply,hc,torusFourierHeat_unit_add_apply,
    torusFourierHeat_unit_add_apply,←a.corr_eq,←Backheat.heat_boost a.a a.positive]
  congr 2
  ring

def stripDiff (ha : 2*τ ≤ a.S/8) (hb : 2*τ ≤ b.S/8) := strip a ha - strip b hb

variable {ha : 2*τ ≤ a.S/8} {hb : 2*τ ≤ b.S/8}

theorem stripDiff_heat (u : UnitTorusL2) :
    H (stripDiff a b ha hb (H u)) = exchange a b u := by
  rw [stripDiff,ContinuousLinearMap.sub_apply,map_sub,strip_heat a hτ,strip_heat b hτ]
  rfl

theorem stripDiff_norm (h : b.S ≤ a.S) :
    ‖stripDiff a b ha hb‖ ≤ 4/b.S := by
  have hu := (strip_norm a ha).trans
    (div_le_div_of_nonneg_left (by norm_num) b.positive h)
  exact (norm_sub_le _ _).trans ((add_le_add hu (strip_norm b hb)).trans_eq (by ring))

end Critical.Tangent.Reading

