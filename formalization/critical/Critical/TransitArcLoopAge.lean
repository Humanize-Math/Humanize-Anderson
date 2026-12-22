import Critical.TransitArcLoopSpeed
import Critical.TransitArcLoopRelative
noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)




open Warm (shade shade_pos shade_weight veil veil_pos anySlot slots all_routes)
variable {D g H : ℝ}
local notation "s" => radiusTime t

variable {N σ r y : ℝ}
local notation "R" => Origin.root N

def thirdCost (N σ r t : ℝ) :=
  σ/Origin.root N^136 + σ/Origin.root N^88 * Real.exp (r-t)

def thirdLimit (N σ r t : ℝ) (k l j : I) :=
  thirdCost N σ r t * radiusTime t / veil (radiusTime t) k l j

theorem thirdCost_pos (hn : 0 < N) (hs : 0 < σ) (r t : ℝ) : 0 < thirdCost N σ r t := by
  unfold thirdCost Origin.root
  positivity

theorem thirdLimit_scaled (N σ r t : ℝ) (k l j : I) :
    thirdLimit N σ r t k l j / Real.exp t =
      (σ/Origin.root N^136 * Real.exp t + σ/Origin.root N^88 * Real.exp r) /
        veil (radiusTime t) k l j := by
  rw [thirdLimit,thirdCost,Real.exp_sub,div_right_comm,radiusTime,sq,← mul_assoc,
    mul_div_cancel_right₀ _ (Real.exp_pos t).ne',add_mul,mul_assoc,div_mul_cancel₀ _ (Real.exp_pos t).ne']

theorem thirdLimit_rising (hn : 0 < N) (hs : 0 < σ) (r : ℝ) (k l j : I) :
    Rising (fun u => thirdLimit N σ r u k l j) := by
  refine ⟨fun u => div_pos (mul_pos (thirdCost_pos hn hs r u) (pos u)) (veil_pos _ _ _ _),?_⟩
  intro t y hu
  have hh : 0 < R := by unfold Origin.root;positivity
  have he : radiusTime t ≤ radiusTime y :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hu) _
  have hx (k) : shade (radiusTime y) k ≤ shade (radiusTime t) k := by
    refine pow_le_pow_left₀ (Warm.leg_pos _ _).le (Real.exp_le_exp.mpr ?_) 2
    exact mul_le_mul_of_nonneg_right (by linarith only [he]) (squareSum_nonneg _)
  have hz : veil (radiusTime y) k l j ≤ veil (radiusTime t) k l j :=
    mul_le_mul (mul_le_mul (hx k) (hx l) (shade_pos _ _).le (shade_pos _ _).le)
      (hx j) (shade_pos _ _).le (mul_pos (shade_pos _ _) (shade_pos _ _)).le
  dsimp only
  rw [thirdLimit_scaled,thirdLimit_scaled]
  exact (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (by positivity)) le_rfl)
    (veil_pos _ _ _ _).le).trans (div_le_div_of_nonneg_left (by positivity)
      (veil_pos _ _ _ _) hz)

theorem Wide.initial_price (hn : Wide N) (hs : 0 ≤ σ) (r : ℝ) :
    σ/(R)^89 ≤ thirdCost N σ r r / 4 := by
  have hh : 4 ≤ R := by linarith only [hn.2.1]
  have hp : 0 < R := by linarith only [hh]
  rw [thirdCost,sub_self,Real.exp_zero,mul_one,le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ σ*(R)^88 by positivity)]

theorem Wide.fresh_price (hn : Wide N) (hs : 0 ≤ σ) (r t : ℝ) :
    σ/(R)^137 ≤ thirdCost N σ r t / 4 := by
  have hh : 4 ≤ R := by linarith only [hn.2.1]
  have hp : 0 < R := by linarith only [hh]
  rw [thirdCost,le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ σ*(R)^136 by positivity)]

end Critical.Tangent.Cubic.Feed
