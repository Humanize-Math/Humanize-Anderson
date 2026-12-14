import FixedMass.PhysicalPointMeanResmooth
import FixedMass.PhysicalHeatKernelSpatialDecay
import FixedMass.NonlinearScheduleLimits
import FixedMass.PhysicalNonlinearPointResmoothing

/-! Weighted deterministic pointwise mean from the physical first
cumulant at a fixed smaller radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance (priority := 2000) pointMeanScaleFinDecEq : DecidableEq (Fin 1) := Classical.decEq _

set_option maxHeartbeats 2300000 in
theorem exists_physicalEarlyPointMean_le {m δ α a : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (ha : 1 < a) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {r b D H : ℝ} [Fact (0 < (1:ℝ)/r)]
      (hb : 0 < b) (hr : 0 < r) (hbr : r = a*b) (hD : 0 ≤ D) (hH : 0 ≤ H),
      b ≤ 1 → 2*Real.pi*b ≤ 1 → 4*(α*b^2) ≤ 1 → 2*Real.sqrt (2*α) ≤ 1/r →
      ∀ (U : ScreeningPotentialSection Ω),
      (∀ ω, physicalScreeningGapAt m hm hb δ (U.operator ω)) →
      let ht := mul_pos hα (sq_pos_of_pos hb)
      let hp := mul_pos hα (sq_pos_of_pos hr)
      let V (ω : Ω) := effectivePotential (cutoffGreen m (b^2) hm (pow_pos hb 2)) (U.operator ω)
      (∀ a x, physicalHeatCumulant P ht (fun _ : Fin 1 ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : Fin 1 ↦ V) x) →
      ordinaryCumulantNorm 1 b (physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder) ≤ D →
      ∀ y : UnitTorus,
        r^6*uvScaledRelativeWeight r 16 y*‖∫ ω, physicalHeatSmoothedKernel hp (V ω) (0,y) ∂P‖ ≤
          B*((1+H)^8*D+Real.exp (-(γ/2)*H)) := by
  let τ := 2*α*(1-a⁻¹^2)
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hInv : a⁻¹ < 1 := (inv_lt_one₀ ha₀).2 ha
  have hSq : a⁻¹^2 < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ hInv (inv_nonneg.mpr ha₀.le) (by decide : (2:ℕ) ≠ 0)
  have hτ : 0 < τ := mul_pos (by positivity) (sub_pos.mpr hSq)
  obtain ⟨D,hD,hConv⟩ := exists_physicalRelativeMean_weighted_heatConvolution_le hτ
    (show 0 < 2*α by positivity)
  obtain ⟨C,γ,hC,hγ,hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  obtain ⟨E,hE,hWeight⟩ := exists_integral_physicalRelativeMean_weight16_le hγ
  refine ⟨D*a^2*max 1 (C*E),γ,by positivity,hγ,?_⟩
  intro Ω _ P _ r b A H _ hb hr hbr hA hH hb₁ hπ hTime hPer U hGap ht hp V hStat hProfile y
  let s := α*(r^2-b^2)
  have hSmall : b < r := by
    rw [hbr]
    exact lt_mul_of_one_lt_left hb ha
  have hs : 0 < s := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hSmall hb.le (by decide)))
  let M (x : UnitTorus) := ∫ ω, physicalHeatSmoothedKernel ht (V ω) (0,x) ∂P
  let T := U.bound*b^2
  let B := (T+T^2/δ)/b^2
  have hT : 0 ≤ T := mul_nonneg U.bound_nonneg (sq_nonneg _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hU : U.bound ≤ T/b^2 := by dsimp only [T]; rw [mul_div_cancel_right₀ _ (pow_pos hb 2).ne']
  have hNorm (ω : Ω) : ‖V ω‖ ≤ B :=
    effectivePotential_norm_le_of_scaled_gap hm hb hδ hT U ω hU (hGap ω)
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    (U.measurable_effectiveAction m (b^2) hm (pow_pos hb 2) f).fst
  have hCumulant := continuous_physicalHeatCumulant_of_operator_bound P ht hB (fun _ : Fin 1 ↦ V)
    (fun _ ↦ hV) (fun _ ↦ hNorm)
  have hRel : Continuous (physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder) :=
    hCumulant.comp (by
      apply continuous_pi
      intro i
      change Continuous (fun z : Fin 1 → UnitTorus ↦
        Fin.cons (α := fun _ ↦ UnitTorus) 0 z (physicalMeanEndpointOrder i))
      refine Fin.cases ?_ (fun j ↦ ?_) (physicalMeanEndpointOrder i)
      · simp only [Fin.cons_zero]
        exact continuous_const
      · simp only [Fin.cons_succ]
        exact continuous_apply j)
  have hM : Continuous M := by
    let f (z : UnitTorus) (_ : Fin 1) := z
    have h : Continuous (physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder ∘ f) :=
      hRel.comp (continuous_pi (fun _ : Fin 1 ↦ continuous_id))
    have he : physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder ∘ f = M := by
      funext z
      exact @physicalRelativeCumulant_mean_eq_expectedHeatKernel Ω _ P _ ht V (f z)
    rw [he] at h
    exact h
  have hMpow (x : UnitTorus) : ‖M x‖ ≤ C*b⁻¹^6*Real.exp (-γ*(dist x 0/b)) := by
    change ‖∫ ω, physicalHeatSmoothedKernel ht (V ω) (0,x) ∂P‖ ≤ _
    have h := norm_integral_le_of_norm_le_const
      (f := fun ω ↦ physicalHeatSmoothedKernel ht (V ω) (0,x)) (μ := P)
      (ae_of_all _ fun ω ↦ hDecay hb hb₁ hπ hTime U ω (hGap ω) 0 x)
    simpa only [measureReal_univ_eq_one,mul_one,dist_comm (0:UnitTorus) x] using h
  have hW8 : b^2*(∫ x, uvScaledRelativeWeight b 8 x*‖M x‖) ≤ A := by
    rw [ordinaryCumulantNorm_mean_eq_relative_weighted_integral] at hProfile
    exact hProfile
  have hW16 := (hWeight hb hC hH M hM hMpow).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hW8 (by positivity)) _)
  have hEq : r^2*τ = s+s := by
    dsimp only [τ,s]
    rw [hbr]
    field_simp [ha₀.ne']
    ring
  have hθ : α*r^2 = s+α*b^2 := by dsimp only [s]; ring
  have hCon := integral_physicalHeatMean_eq_relative_convolution P hs ht hB V hV hNorm hStat y
  have hTimeEq : (fun ω ↦ physicalHeatSmoothedKernel hp (V ω) (0,y)) =
      fun ω ↦ physicalHeatSmoothedKernel (add_pos hs ht) (V ω) (0,y) :=
    funext (fun ω ↦ physicalHeatSmoothedKernel_congr_time hp _ hθ (V ω) _ _)
  rw [hTimeEq,hCon,← hEq]
  have hτT : τ ≤ 2*α := mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))
  have h := hConv hb hr hSmall.le hPer (show τ ∈ Icc τ (2*α) from ⟨le_rfl,hτT⟩) M hM y
  change _ ≤ D*(r/b)^2*(b^2*(∫ x, uvScaledRelativeWeight b 16 x*‖M x‖)) at h
  have hRat : r/b = a := by rw [hbr,mul_div_cancel_right₀ _ hb.ne']
  rw [hRat] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hW16 (by positivity)).trans ?_)
  let J := (1+H)^8*A
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have h₁ : J ≤ max 1 (C*E)*J :=
    (le_mul_of_one_le_left hJ (le_max_left _ _))
  have h₂ : (C*E)*Real.exp (-(γ/2)*H) ≤ max 1 (C*E)*Real.exp (-(γ/2)*H) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ D*a^2)).trans_eq
    (by change D*a^2*(max 1 (C*E)*J+max 1 (C*E)*Real.exp (-(γ/2)*H)) = _;
        rw [← mul_add,← mul_assoc])

end FixedMass
