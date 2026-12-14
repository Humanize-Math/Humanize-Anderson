import FixedMass.PhysicalCumulantClosedIntervalNorm
import FixedMass.ScreeningPhysicalScaleGap

/-! A common log-scale neighbourhood bound for the fixed screened
potential on a closed interval with a positive lower form. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem ScreeningPotentialSection.exists_local_logScale_bounds {Ω : Type*} [MeasurableSpace Ω]
    (U : ScreeningPotentialSection Ω) {m r₀ a b c : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (hc : 0 < c)
    (hGap : ∀ s ∈ Icc a b, ∀ ω (f : UnitTorusDomain),
      c*‖(f : UnitTorusL2)‖^2 ≤
        (⟪(f : UnitTorusL2), screenedOperator m (cutoffTime r₀ s) hm (cutoffTime_pos hr s)
          (U.operator ω) f⟫_ℂ).re) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s ∈ Icc a b, ∃ d > 0,
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1 - U.operator ω * cutoffGreenLog m hm r₀ u)) ∧
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U.operator u ω‖ ≤ D) ∧
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr u‖ ≤ D) := by
  let τ := cutoffTime r₀
  let t₀ := τ (a-1)
  let c₀ := c/2
  let DV := U.bound + U.bound^2*c₀⁻¹
  let DH := 2*τ (b+1)
  have hc₀ : 0 < c₀ := half_pos hc
  have ht₀ : 0 < t₀ := cutoffTime_pos hr _
  have hDV : 0 ≤ DV := by
    exact add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc₀.le))
  have hDH : 0 ≤ DH := mul_nonneg (by norm_num) (cutoffTime_pos hr _).le
  refine ⟨DV+DH,add_nonneg hDV hDH,?_⟩
  have hmono : Monotone τ := fun x y hxy ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy (by norm_num)))
      (sq_nonneg r₀)
  intro s hs
  have hCont : Continuous (fun u ↦ (4/t₀^2)*‖τ u-τ s‖) := by
    have hτ : Continuous τ := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact continuous_const.mul (hτ.sub continuous_const).norm
  have hSmall : ∀ᶠ u in 𝓝 s, (4/t₀^2)*‖τ u-τ s‖ < c₀ :=
    hCont.continuousAt.eventually_lt continuousAt_const (by simpa only [sub_self,norm_zero,mul_zero] using hc₀)
  obtain ⟨d,hd,hBd⟩ := Metric.eventually_nhds_iff.mp hSmall
  let η := min d 1
  have hη : 0 < η := lt_min hd zero_lt_one
  refine ⟨η,hη,?_⟩
  have htU (u : ℝ) (hu : u ∈ Metric.ball s η) : a-1 ≤ u ∧ u ≤ b+1 := by
    have h0 : dist u s < (1 : ℝ) := (Metric.mem_ball.mp hu).trans_le (min_le_right _ _)
    rw [Real.dist_eq,abs_lt] at h0
    constructor <;> linarith only [hs.1,hs.2,h0.1,h0.2]
  have hLower (u : ℝ) (hu : u ∈ Metric.ball s η) (ω : Ω) (f : UnitTorusDomain) :
      c₀*‖(f : UnitTorusL2)‖^2 ≤
        (⟪(f : UnitTorusL2), screenedOperator m (τ u) hm (cutoffTime_pos hr u) (U.operator ω) f⟫_ℂ).re := by
    let x := (f : UnitTorusL2)
    let T := freeCorrection m (τ u) hm (cutoffTime_pos hr u) -
      freeCorrection m (τ s) hm (cutoffTime_pos hr s)
    have hT : ‖T‖ ≤ c₀ := (freeCorrection_norm_sub_le hm ht₀ (hmono (htU u hu).1)
      (hmono (by linarith only [hs.1]))).trans (hBd ((Metric.mem_ball.mp hu).trans_le (min_le_left _ _))).le
    have hQ : - (c₀ * ‖x‖^2) ≤ (⟪x,T x⟫_ℂ).re := by
      have hh : |(⟪x,T x⟫_ℂ).re| ≤ c₀*‖x‖^2 := calc
        _ ≤ ‖x‖*‖T x‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖x‖*(c₀*‖x‖) := mul_le_mul_of_nonneg_left
          ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _)
        _ = _ := by ring
      exact (abs_le.mp hh).1
    have hEq : screenedOperator m (τ u) hm (cutoffTime_pos hr u) (U.operator ω) f =
        screenedOperator m (τ s) hm (cutoffTime_pos hr s) (U.operator ω) f + T x := by
      change bareDomainOperator m f + freeCorrection m (τ u) hm (cutoffTime_pos hr u) x - U.operator ω x =
        bareDomainOperator m f + freeCorrection m (τ s) hm (cutoffTime_pos hr s) x - U.operator ω x +
          (freeCorrection m (τ u) hm (cutoffTime_pos hr u) x -
            freeCorrection m (τ s) hm (cutoffTime_pos hr s) x)
      abel
    rw [hEq,inner_add_right,Complex.add_re]
    have h0 := hGap s hs ω f
    change c*‖x‖^2 ≤ _ at h0
    dsimp only [c₀] at hQ ⊢
    linarith only [h0,hQ]
  refine ⟨?_,?_,?_⟩
  · intro u hu ω
    have hK : cutoffGreenLog m hm r₀ u = cutoffGreen m (τ u) hm (cutoffTime_pos hr u) :=
      cutoffGreenPath_of_pos hm (cutoffTime_pos hr u)
    rw [hK]
    exact screenedFactor_isUnit_of_positive_gap hm (cutoffTime_pos hr u) hc₀ _
      (U.operator_inner_symmetric ω) (hLower u hu ω)
  · intro u hu ω
    change ‖effectivePotential (cutoffGreenLog m hm r₀ u) (U.operator ω)‖ ≤ _
    have hK : cutoffGreenLog m hm r₀ u = cutoffGreen m (τ u) hm (cutoffTime_pos hr u) :=
      cutoffGreenPath_of_pos hm (cutoffTime_pos hr u)
    rw [hK]
    refine ((effective_fields_norm_le hm (cutoffTime_pos hr u) hc₀ _ (U.operator_inner_symmetric ω)
      (hLower u hu ω)).1.trans ?_).trans (le_add_of_nonneg_right hDH)
    exact add_le_add (U.operator_norm_le ω) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le ω) _) (inv_nonneg.mpr hc₀.le))
  · intro u hu
    exact (cutoffHeatLog_norm_le_of_le hm hr (htU u hu).2).trans (le_add_of_nonneg_left hDV)

end FixedMass

