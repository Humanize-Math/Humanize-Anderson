import Critical.TransitArcReplayResult
import Critical.TransitArcShiftedCell

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcReplayPricesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcReplayPricesSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

theorem replay_price_le (hx : 256 ≤ X) :
    2*replayPrice X + 2*X^4 ≤ X^8 := by
  obtain ⟨Y,hY,rfl⟩ := exists_nonneg_add_of_le hx
  unfold replayPrice drivenPrice replayCost replaySourcePrice
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem replay_fee_le (hx : 256 ≤ X) (hc : C ≤ X) :
    approxFee (replayPrice X) C (1/X^3) ≤ X^8 := by
  have hp : 0 < X := lt_of_lt_of_le (by norm_num) hx
  have hu : 1 ≤ X := le_trans (by norm_num) hx
  have hh : 1/X^3 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hu)
  have he : 2*C/(1/X^3) ≤ 2*X^4 := by
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) ?_
    rw [div_div_eq_mul_div,div_one]
    exact le_of_eq (by ring)
  unfold approxFee
  rw [← mul_one_add,mul_comm (replayPrice X)]
  exact (add_le_add (show (1+1/X^3)*replayPrice X ≤ 2*replayPrice X from
    mul_le_mul_of_nonneg_right (by linarith only [hh]) (replayPrice_nonneg hp.le)) he).trans
    (replay_price_le hx)

namespace ReplayPair
variable (p : ReplayPair d e G G' a L w t δ B X u)
include p

theorem one : 1 ≤ X := le_trans (by norm_num) p.large

theorem ample : 2*X ≤ X^8 := by
  have hp := p.pos
  exact (mul_le_mul_of_nonneg_right (le_trans (by norm_num : (2:ℝ) ≤ 256) p.large) hp.le).trans
    (by rw [← sq]; exact pow_le_pow_right₀ p.one (by decide))

theorem second (z : Ω) : ‖e.V z‖ ≤ 2*X := by
  have hk := p.change z
  rw [abs_inv,abs_of_pos p.step,inv_mul_le_iff₀ p.step] at hk
  have hu : u ≤ 1 := (p.small_step p.short).trans (by norm_num)
  have hh := norm_sub_le_norm_sub_add_norm_sub (e.V z) (d.V z) 0
  rw [sub_zero,sub_zero] at hh
  refine hh.trans ?_
  rw [two_mul]
  exact add_le_add (hk.trans (mul_le_of_le_one_left p.pos.le hu)) (p.base z)

theorem value_norm : t/δ ≤ X :=
  p.relax.trans (p.scale_bound.trans (mul_le_of_le_one_left p.pos.le p.unit_time))

theorem derivative_norm (z : Ω) :
    ‖replayQuotient d e a L t u z‖ ≤ X^8 := by
  have hp := p.pos
  refine (p.quotient_norm z).trans ((mul_le_of_le_one_left (replayPrice_nonneg hp.le)
    (pow_le_one₀ p.width.le p.unit)).trans ?_)
  linarith only [replay_price_le p.large,replayPrice_nonneg hp.le,show 0 ≤ X^4 by positivity]

end ReplayPair
end Critical.LinearFlow.Meter
