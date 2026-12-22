import Critical.TangentFlowSpaceAccept
import Critical.TransitArcLoopLimits


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcTurnNearInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
open scoped ENNReal ContinuousMap
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)


variable {U : Tap → Slot Ω} {s D g H : ℝ} {U₀ V : Channels Ω}




variable {X Y : Tap → Slot Ω} {r C A ε σ N : ℝ}

theorem Near.raise {u : ℂ} (h : Near s r A D u) (hle : D ≤ H) : Near s r A H u :=
  ⟨h.point.trans hle,fun ha => (h.outer ha).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))⟩

theorem reach_mass (hn : 1 ≤ reach N) : 1 ≤ massFactor (reach N) :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn)

theorem ledger_turn (hl : Ledger N C) (hs : 0 < s) (hu : s ≤ 1) :
    32*overhead (C*reach N^4) (reach N)*massFactor (reach N)*(1/N^10) ≤ 1/N^9 := by
  let L := overhead (C*reach N^4) (reach N)*massFactor (reach N)
  have he : 1 ≤ L := one_le_mul_of_one_le_of_one_le (hl.space hs hu).one (reach_mass hl.wide)
  have hp := zero_lt_one.trans_le hl.large
  have hh : 32*L ≤ N := by
    refine le_trans ?_ (hl.arc.trans ?_)
    · change 32*L ≤ 2048000000*4000257*L^2
      linarith only [he,sq_nonneg (L-1)]
    rw [reach_power hp]
    exact reach_le hl.large
  rw [mul_assoc (32:ℝ),← mul_div_assoc,mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hh (show 0 ≤ N^9 by positivity)).trans_eq (by ring)

theorem window_scales (hn : 1 ≤ N) (hs : 0 ≤ σ) :
    (1/Real.sqrt N)^2 ≤ 1 ∧
    1/Real.sqrt N * Feed.duoScale N σ ≤ σ ∧
    (1/Real.sqrt N)^2 * Feed.duoScale N σ ≤ σ := by
  have hp := zero_lt_one.trans_le hn
  have he : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hn
  have hg := (one_div_le_one_div_of_le zero_lt_one he).trans_eq (by norm_num : (1:ℝ)/1 = 1)
  have hm : Origin.root N^10 ≤ Real.sqrt N := by
    rw [Origin.root,← Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have ht : 1/Real.sqrt N * Feed.duoScale N σ ≤ σ := by
    rw [Feed.duoScale,← mul_assoc,one_div]
    exact mul_le_of_le_one_left hs (by rw [inv_mul_le_iff₀ (by positivity),mul_one];exact hm)
  refine ⟨pow_le_one₀ (by positivity) hg,ht,?_⟩
  have hq : 0 ≤ Feed.duoScale N σ := mul_nonneg (by positivity) hs
  rw [sq]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hg) hq).trans ht

end Warm
end Critical.Tangent.Cubic
