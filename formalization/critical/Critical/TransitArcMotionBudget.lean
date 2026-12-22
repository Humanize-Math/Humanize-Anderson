import Critical.TransitArcLegOuterGeometry

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass
open Shield.Alarm.OffBall.Source
set_option maxHeartbeats 260000

variable {γ κ ρ w R N ξ C α : ℝ} {x y z p q : UnitTorus}


variable {K D H F L c A M : ℝ}

structure MotionBudget (D γ K F L H c ξ C α N : ℝ) : Prop where
  scale : OuterScale γ (128*α) α K ξ C N
  space : 128*α ≤ γ
  samples : α ≤ min (c/2) (γ/64)
  width : 128 ≤ legLimit (ξ/2) N
  inside : L ≤ legLimit (ξ/2) N
  cheap : 4*K ≤ N
  cost : 4*K^2*F*(2*D+H) ≤ N
  small : ξ ≤ 1

theorem motion_budgets (hg : 0 < γ) (hc : 0 < c) (hx : 0 < ξ) (hu : ξ ≤ 1)
    (D K F L H : ℝ) :
    ∃ α₀ > (0:ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ C, 2 ≤ C →
      ∀ᶠ N in atTop, MotionBudget D γ K F L H c ξ C α N := by
  obtain ⟨b,hb,h⟩ := outer_scales hg hg hx K
  refine ⟨min b (min (γ/128) (c/2)),by positivity,?_⟩
  intro α ha hα C hC
  have ha' := hα.trans (min_le_right _ _)
  have he := ha'.trans (min_le_left _ _)
  have htend : Tendsto (legLimit (ξ/2)) atTop atTop :=
    tendsto_rpow_atTop (show 0 < ξ/2/16 by positivity)
  filter_upwards [h α ha (hα.trans (min_le_left _ _)) C hC,
    htend.eventually (eventually_ge_atTop 128),htend.eventually (eventually_ge_atTop L),
    eventually_ge_atTop (4*K),eventually_ge_atTop (4*K^2*F*(2*D+H))]
    with N e h₁ h₂ h₃ h₄
  exact ⟨⟨ha,e.space,by linarith only [ha],e.large,hC,e.price,e.cheap,e.distant,e.smaller⟩,
    by linarith only [he],le_min (ha'.trans (min_le_right _ _)) (by linarith only [he,hg]),
    h₁,h₂,h₃,h₄,hu⟩

namespace MotionBudget

theorem power (e : MotionBudget D γ K F L H c ξ C α N) : 2*K*N ≤ N^C := by
  have hu : N*N ≤ N^C := by
    simpa [sq] using Real.rpow_le_rpow_of_exponent_le e.scale.large e.scale.cost
  exact (mul_le_mul_of_nonneg_right e.scale.cheap (zero_le_one.trans e.scale.large)).trans hu

theorem crude (e : MotionBudget D γ K F L H c ξ C α N) (hm : N ≤ M) :
    K*N ≤ Real.exp (C*M) := by
  have hn := zero_le_one.trans e.scale.large
  have hk : K ≤ N := by linarith only [hn,e.scale.cheap]
  have hl : N ≤ Real.exp M := by linarith only [Real.add_one_le_exp M,hm]
  refine (mul_le_mul (hk.trans hl) hl hn (Real.exp_pos M).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right e.scale.cost (hn.trans hm)]

theorem far (e : MotionBudget D γ K F L H c ξ C α N)
    (hw : 0 < w) (ha : 0 ≤ A) (hx : R/128 ≤ dist p q) :
    2*(K*(A*(N*edge (128*α) w p q))) ≤ A*(N^C*Real.exp (-α*(R/w))+w^8) := by
  have hn := zero_le_one.trans e.scale.large
  have he : edge (128*α) w p q ≤ Real.exp (-α*(R/w)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul,neg_mul]
    apply neg_le_neg
    rw [show α*(R/w) = 128*α*(R/128/w) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx hw.le)
      (mul_nonneg (by norm_num) e.scale.positive.le)
  have ht := mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
    (mul_le_mul e.power he (Real.exp_pos _).le (by positivity)) (by positivity : 0 ≤ w^8)) ha
  exact le_trans (le_of_eq (by ring)) ht

end MotionBudget
end Critical.LinearFlow.Meter
