import Critical.TangentColumnIdentity
import Critical.AnnulusDriftFilter
import Critical.TangentFlowSpaceProbe

/-! A thermal bound on a Fourier column survives a restart. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open RealAxis.HeatSymbol
open Tangent Tangent.Cubic.Warm Tangent.Even
open scoped FixedMass NNReal InnerProductSpace
local instance tangentColumnHeatInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000

variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a b : Contact Z δ) (z : Z)
local notation "I" => Grid 4
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

variable {t y : ℝ} {μ : Measure Z} {k : I} {B C D : ℝ}
open Tangent.Reading

theorem heat_drop {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (h : τ ≤ σ) (u : H) :
    ‖torusFourierHeat σ hσ u‖ ≤ ‖torusFourierHeat τ hτ u‖ := by
  let T := torusFourierHeat (L := 1) (σ-τ) (sub_nonneg.mpr h)
  have he : T (torusFourierHeat τ hτ u) = torusFourierHeat σ hσ u := by
    unfold T
    rw [torusFourierHeat_unit_add_apply]
    congr 2
    ring
  rw [← he]
  exact (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (torusFourierHeat_norm_le _ _))

theorem wash_drop (h : radiusTime t ≤ radiusTime y) (u : H) : ‖wash y u‖ ≤ ‖wash t u‖ :=
  heat_drop _ _ (by gcongr) u

theorem wash_norm (t : ℝ) (u : H) : ‖wash t u‖ ≤ ‖u‖ :=
  ((torusFourierHeat (radiusTime t/16) (L := 1)
    (div_nonneg (Alarm.Mass.pos _).le (by norm_num))).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _))

theorem wash_exchange (hb : b.S = radiusTime t) (h : b.S ≤ a.S) (u : H) :
    ‖b.a.L b.s u - a.a.L a.s u‖ ≤ 4/b.S*‖wash t u‖ := by
  have ht := warm_pos (Alarm.Mass.pos t)
  have h₁ : 2*(radiusTime t/16) ≤ a.S/8 := by linarith
  have h₂ : 2*(radiusTime t/16) ≤ b.S/8 := by linarith
  rw [norm_sub_rev]
  change ‖exchange a b u‖ ≤ _
  rw [← stripDiff_heat a b ht (ha:=h₁) (hb:=h₂)]
  exact (wash_norm t _).trans (((stripDiff a b h₁ h₂).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (stripDiff_norm a b (ha:=h₁) (hb:=h₂) h) (norm_nonneg _)))

theorem wash_as_field (y : ℝ) (k : I) :
    ‖wash y (planeColumnResidual a z k)‖ ≤ a.S^2 *
      ‖torusFourierHeat (radiusTime y/32) (by have := Alarm.Mass.pos y; positivity)
        (a.field z (e k))‖ := by
  have hs : shortAt a k ≤ a.S := cutoffGreenSymbol_le_time (a.a.pos k)
  have hp := Alarm.Mass.pos y
  have hk : ‖a.a.shortGreen a.s‖ ≤ a.S := torusFourierMultiplier_norm_le _ _ _
  have hx := heat_drop (show 0 ≤ radiusTime y/32 by positivity)
    (show 0 ≤ radiusTime y/16 by positivity) (by linarith) (a.field z (e k))
  unfold wash
  rw [error_as_field,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (short_pos _ _).le,
    heat_green a (warm_pos hp),sq,mul_assoc]
  exact mul_le_mul hs (((a.a.shortGreen a.s).le_opNorm _).trans (mul_le_mul hk hx
    (norm_nonneg _) a.positive.le)) (norm_nonneg _) a.positive.le

end Critical.Shield.Method.Vary.Gauge.Shot
