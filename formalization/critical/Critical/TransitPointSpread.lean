import Critical.MeterSpread

/-! A spatial square bound for the directional velocity of a smoothed mask.
The factor from its density uses only one power of the supremum, since the
other copy has mass one. -/
noncomputable section
namespace Critical.Shield.Density
open PAM4D FixedMass MeasureTheory
open scoped FixedMass ContinuousMap
local instance transitPointSpreadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000
variable (d : Density) {w : ℝ} (hw : 0 < w)

def squareConstant := (mollifierStencil 4 1).card * |d.φ.bound|

theorem squareConstant_nonneg : 0 ≤ d.squareConstant := by
  unfold squareConstant
  positivity

theorem point_bound (hu : w ≤ 1) (x y : UnitTorus) :
    d.ρ hw (x,y) ≤ d.squareConstant / w^4 := by
  rw [d.formula]
  have hr := (mul_le_of_le_one_left d.φ.radius_nonneg hu).trans d.small
  have he := realMollifierDilation4_support hw d.φ.support
  have h := torusRealMollifier_abs_le (L := 1) le_rfl zero_le_one
    (fun z hz => he z (hr.trans_lt hz)) (realMollifierDilation4_abs_bound hw d.φ.bounded) (x-y)
  refine (le_abs_self _).trans (h.trans ?_)
  rw [squareConstant,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
    (by positivity)

private theorem jensen (ρ F G : UnitTorus → ℝ) (C : ℝ)
    (hρ : Integrable ρ volume) (hF : Integrable (fun y => F y * ρ y) volume)
    (hG : Integrable G volume)
    (hm : (∫ y, ρ y ∂volume) = 1) (hp : ∀ y, 0 ≤ ρ y)
    (hb : ∀ y, ρ y ≤ C) (h : ∀ y, (F y)^2 ≤ G y) :
    (∫ y, F y * ρ y ∂volume)^2 ≤ C * ∫ y, G y ∂volume := by
  let a := ∫ y, F y * ρ y ∂volume
  have he : ∀ y, 2*a*(F y * ρ y) - a^2 * ρ y ≤ C * G y := by
    intro y
    calc
      _ = ρ y * (2*a*F y - a^2) := by ring
      _ ≤ ρ y * (F y)^2 := mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg (a-F y)]) (hp y)
      _ ≤ _ := mul_le_mul (hb y) (h y) (sq_nonneg _) ((hp y).trans (hb y))
  have hi := integral_mono ((hF.const_mul (2*a)).sub (hρ.const_mul (a^2))) (hG.const_mul C) he
  simp only [Pi.sub_apply] at hi
  rw [integral_sub (hF.const_mul (2*a)) (hρ.const_mul (a^2)),
    integral_const_mul,integral_const_mul,integral_const_mul,hm] at hi
  change 2*a*a-a^2*1 ≤ _ at hi
  change a^2 ≤ _
  linarith only [hi]

theorem spread_square (hu : w ≤ 1) {F G : UnitTorus → ℝ} (h : ∀ y, (F y)^2 ≤ G y)
    (hg : Integrable G volume) :
    ‖d.spread hw F‖^2 ≤ (d.squareConstant/w^4) * ∫ y, G y ∂volume := by
  have hp := mul_nonneg (div_nonneg d.squareConstant_nonneg (pow_nonneg hw.le 4))
    (integral_nonneg (μ := volume) (fun y => (sq_nonneg _).trans (h y)))
  by_cases hi : Integrable (fun y => F y • d.sectionAt hw y) volume
  · rw [← Real.le_sqrt (norm_nonneg _) hp]
    refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun x => ?_
    rw [Real.le_sqrt (norm_nonneg _) hp,Real.norm_eq_abs,sq_abs]
    change (ContinuousMap.evalCLM ℝ x (d.spread hw F))^2 ≤ _
    rw [spread,← (ContinuousMap.evalCLM ℝ x).integral_comp_comm hi]
    have hc : Continuous (fun y => d.ρ hw (x,y)) :=
      (d.continuous hw).comp (continuous_const.prodMk continuous_id)
    exact jensen (fun y => d.ρ hw (x,y)) F G _
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((ContinuousMap.evalCLM ℝ x).integrable_comp hi) hg
      (d.unit hw x) (d.nonneg hw x) (d.point_bound hw hu x) h
  · rw [spread,integral_undef hi,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact hp

end Critical.Shield.Density
