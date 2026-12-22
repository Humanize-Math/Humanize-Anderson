import Critical.TransitFreezeInsert
import Critical.TransitTangentBridge

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitFreezeLegsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


namespace Pin
open Gauge.Shot (boost boost_norm heat_boost warm_pos)

variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (d : Contact Y β) (z : Y)
  (ha : Screen.Near d.a β) (hd : β ≤ 1)

def gain := boost d.a d.positive - boost Screen.iso d.positive
def heat : Operator := torusFourierHeat _ (warm_pos d.positive).le
def inside := (1:Operator) + gain d * d.fixedG z * heat d
def outside := (1:Operator) + heat d * d.fixedG z * gain d

theorem gain_pair : heat d * gain d = diff d ∧ gain d * heat d = diff d := by
  have he : heat d * gain d = diff d := by
    ext x : 1
    rw [heat,ContinuousLinearMap.mul_apply,gain,ContinuousLinearMap.sub_apply,map_sub,
      heat_boost,heat_boost,d.corr_eq,d.corr_eq,diff,ContinuousLinearMap.sub_apply]
  refine ⟨he,?_⟩
  rw [← he,gain,mul_sub,sub_mul]
  have hc (a : RealAxis.HeatSymbol) : boost a d.positive * heat d = heat d * boost a d.positive := by
    ext x : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,heat,boost,
      torusFourierMultiplier_repr,torusFourierHeat_repr,torusFourierHeat_repr,
      torusFourierMultiplier_repr,mul_left_comm]
  rw [hc,hc]

theorem leg_left : exterior Screen.iso d.s * outside d z * heat d =
    Screen.iso.F d.s * leave d z := by
  have he : outside d z * heat d = heat d * leave d z := by
    rw [outside,leave,add_mul,mul_add,one_mul,mul_one,mul_assoc _ (gain d),
      (gain_pair d).2,mul_assoc]
  have hx : exterior Screen.iso d.s * heat d = Screen.iso.F d.s :=
    (exterior_pair Screen.iso d.s).2
  rw [mul_assoc,he,← mul_assoc,hx]

theorem leg_right : heat d * (inside d z * exterior Screen.iso d.s) =
    enter d z * Screen.iso.F d.s := by
  have he : heat d * inside d z = enter d z * heat d := by
    rw [inside,enter,mul_add,add_mul,mul_one,one_mul,← mul_assoc,← mul_assoc,(gain_pair d).1]
  have hx : heat d * exterior Screen.iso d.s = Screen.iso.F d.s :=
    (exterior_pair Screen.iso d.s).1
  rw [← mul_assoc,he,mul_assoc,hx]

theorem norm_step {X Y : Operator} {u v : ℝ} (hx : ‖X‖ ≤ u) (hy : ‖Y‖ ≤ v) :
    ‖X * Y‖ ≤ u * v :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

include ha hd
theorem cost :
    ‖outside d z‖ ≤ 1 + 8/β ∧ ‖inside d z‖ ≤ 1 + 8/β := by
  have hb : ‖gain d‖ ≤ 2/d.S + 2/d.S :=
    (norm_sub_le _ _).trans (add_le_add (boost_norm _ _) (boost_norm _ _))
  have hg := (d.fixed_spec ha hd z).2
  have hu : ‖heat d‖ ≤ 1 := torusFourierHeat_norm_le _ _
  have hs := d.positive
  have hp := d.pos
  have ho : ‖(1:Operator)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  constructor
  · exact (norm_add_le _ _).trans (add_le_add ho
      ((norm_step (norm_step hu hg) hb).trans_eq (by field_simp; ring)))
  exact (norm_add_le _ _).trans (add_le_add ho
    ((norm_step (norm_step hb hg) hu).trans_eq (by field_simp; ring)))

end Pin
end Critical.Shield.Method.Vary.Lens
