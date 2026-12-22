import Critical.MeterSandwich

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate ContDiff
local instance arcKineticLiftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
local notation "State" => Trajectory.Body
local notation "H" => UnitTorusL2
local notation "D₀" => UnitTorusDomain

namespace Gauge
namespace Shot

variable {Z : Type} [MeasurableSpace Z] {δ Q : ℝ} (a : Contact Z δ) (z : Z)

theorem graph_scale {f : H} (hq : 6 ≤ Q)
    (hu : ‖a.G z‖ ≤ Q) (hV : ‖a.b.V z‖ ≤ Q^7) (hs : a.S⁻¹ ≤ Q^6)
    (hf : ‖f‖ ≤ Q^13) : ‖torusFreeGenerator 1 (lift a z f)‖ ≤ Q^22 := by
  let u := lift a z f
  let L := a.a.L a.s
  have hh : ‖torusFreeGenerator 1 u‖ ≤ 2*‖a.b.ref.D u‖ := by
    have hu := norm_sub_norm_le (torusFreeGenerator 1 u) (a.b.ref.D u)
    rw [norm_sub_rev] at hu
    linarith only [hu,a.b.ref.near u]
  have he : a.b.ref.D u = f - (a.b.V z (a.G z f) + L (a.G z f)) := by
    have he : a.T z u = f := (a.inverse z).apply_inverse f
    rw [Contact.T,RealAxis.HeatSymbol.screened_apply,Sample.apply,add_assoc] at he
    exact eq_sub_of_add_eq he
  have hbase : ‖a.b.ref.D u‖ ≤ ‖f‖+(‖a.b.V z‖+‖L‖)*(‖a.G z‖*‖f‖) := by
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (((a.b.V z).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((a.G z).le_opNorm _)
        (norm_nonneg _))) ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((a.G z).le_opNorm _) (norm_nonneg _))))
  have hp : 1 ≤ Q := by linarith only [hq]
  have hQ := zero_le_one.trans hp
  have ht : ‖L‖ ≤ Q^7 := by
    refine le_trans (b:=a.S⁻¹) ?_ (hs.trans (pow_le_pow_right₀ hp (by decide)))
    unfold L RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  have hx : Q^13 ≤ Q^21 := pow_le_pow_right₀ hp (by decide)
  refine hh.trans ((mul_le_mul_of_nonneg_left hbase (by norm_num)).trans ?_)
  refine le_trans (b:=2*(Q^21+(Q^7+Q^7)*(Q*Q^13))) ?_ ?_
  · gcongr
    exact hf.trans hx
  exact le_trans (le_of_eq (by ring : 2*(Q^21+(Q^7+Q^7)*(Q*Q^13)) = 6*Q^21))
    ((mul_le_mul_of_nonneg_right hq (by positivity)).trans_eq (by ring))

end Shot
end Gauge
end Critical.Shield.Method.Vary
