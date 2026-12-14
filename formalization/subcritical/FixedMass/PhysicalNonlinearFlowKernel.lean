import FixedMass.PhysicalNonlinearInnerHeat
import FixedMass.PhysicalCumulantMeasurability
import FixedMass.PhysicalRoughAllMoments
import FixedMass.NonlinearTripleIntegral

/-! Spatial bound for the real kernel of the factored nonlinear flow
insertion, with the two actual local rough envelopes. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalNonlinearFlowKernel {t : ℝ} (ht : 0 < t) (m r α : ℝ) (V : UnitTorusOperator)
    (x y : UnitTorus) : ℝ :=
  ∫ p, (physicalHeatSmoothedKernel ht V (x,p.1)).re *
    physicalNonlinearInnerHeatKernel m r α p.1 p.2 * (physicalHeatSmoothedKernel ht V (p.2,y)).re
      ∂(volume : Measure UnitTorus).prod volume

set_option maxHeartbeats 1300000 in
theorem measurable_physicalNonlinearFlowKernel {Ω : Type*} [MeasurableSpace Ω] {t : ℝ}
    (ht : 0 < t) (m r α : ℝ) (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f)) :
    Measurable (fun p : (UnitTorus × UnitTorus) × Ω ↦ physicalNonlinearFlowKernel ht m r α (V p.2) p.1.1 p.1.2) := by
  let A (p : (UnitTorus × UnitTorus) × Ω) := (physicalHeatSmoothedKernel ht (V p.2) p.1).re
  let H : UnitTorus × UnitTorus → ℝ := uncurry (physicalNonlinearInnerHeatKernel m r α)
  have hRe : Measurable A :=
    Complex.continuous_re.measurable.comp (measurable_physicalHeatKernelField ht V hV)
  have hSub : Measurable (fun p : UnitTorus × UnitTorus ↦ p.1-p.2) := measurable_fst.sub measurable_snd
  have hK : Measurable H :=
    (Complex.continuous_re.measurable.comp (measurable_physicalResidualConnector m α (r^2))).comp hSub
  exact measurable_integral_triple_kernel volume A H hRe hK

private theorem physicalHeatSmoothedKernel_congr_time {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : s = t) (V : UnitTorusOperator) (p : UnitTorus × UnitTorus) :
    physicalHeatSmoothedKernel hs V p = physicalHeatSmoothedKernel ht V p := by
  subst t
  rfl

set_option maxHeartbeats 1300000 in
theorem physicalNonlinearFlowKernel_eq_operator {m r r₀ α : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (hα : 0 < α) (hα' : α < 1/2) (s : ℝ) (hτ : cutoffTime r₀ s = r^2) (V : UnitTorusOperator)
    (hReal : ∀ x y, ((physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) V (x,y)).re : ℂ) =
      physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) V (x,y)) (x y : UnitTorus) :
    physicalNonlinearFlowKernel (mul_pos hα (sq_pos_of_pos hr)) m r α V x y =
      (physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) (V*cutoffHeatLog m hr₀ s*V) (x,y)).re := by
  let ht := mul_pos hα (sq_pos_of_pos hr)
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let F (p : UnitTorus × UnitTorus) := physicalHeatSmoothedKernel ht V (x,p.1) *
    physicalResidualConnector m α (r^2) (p.1-p.2)*physicalHeatSmoothedKernel ht V (p.2,y)
  have hK (z : UnitTorus) : ((physicalResidualConnector m α (r^2) z).re : ℂ) = physicalResidualConnector m α (r^2) z := by
    simp only [physicalResidualConnector,← Complex.ofReal_mul,Complex.ofReal_re]
  have hKC : Continuous fun p : UnitTorus × UnitTorus ↦ physicalResidualConnector m α (r^2) (p.1-p.2) := by
    unfold physicalResidualConnector
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα' (sq_pos_of_pos hr))).comp
        (continuous_fst.sub continuous_snd)))
  have hXC : Continuous (fun p : UnitTorus × UnitTorus ↦ (x,p.1)) := continuous_const.prodMk continuous_fst
  have hYC : Continuous (fun p : UnitTorus × UnitTorus ↦ (p.2,y)) := continuous_snd.prodMk continuous_const
  have hFC : Continuous F := (((continuous_physicalHeatSmoothedKernel ht V).comp hXC).mul hKC).mul
      ((continuous_physicalHeatSmoothedKernel ht V).comp hYC)
  have hFI : Integrable F ν := hFC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE := physicalHeatSmoothedKernel_cutoffHeatLog_contract (m := m) hr₀ hα hα' s V V x y
  dsimp only at hE
  have hCut := physicalHeatSmoothedKernel_congr_time (mul_pos hα (cutoffTime_pos hr₀ s)) ht
    (congrArg (fun u : ℝ ↦ α*u) hτ)
  simp_rw [hCut] at hE
  rw [hτ] at hE
  change physicalNonlinearFlowKernel ht m r α V x y = _ 
  rw [hE,← integral_prod F hFI]
  have hRe := integral_re (𝕜 := ℂ) hFI
  change (∫ p, (F p).re ∂ν) = (∫ p, F p ∂ν).re at hRe
  rw [← hRe]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only [F]
  rw [← hReal x p.1,← hReal p.2 y,← hK (p.1-p.2)]
  simp only [← Complex.ofReal_mul,Complex.ofReal_re,physicalNonlinearInnerHeatKernel]

private theorem physicalHeatSmoothedKernel_norm_reverse_of_symmetric {t : ℝ} (ht : 0 < t)
    {V : UnitTorusOperator} (hV : ∀ f g, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ) (x y : UnitTorus) :
    ‖physicalHeatSmoothedKernel ht V (x,y)‖ = ‖physicalHeatSmoothedKernel ht V (y,x)‖ := by
  change ‖⟪physicalHeatVector ht x,V (physicalHeatVector ht y)⟫_ℂ‖ =
    ‖⟪physicalHeatVector ht y,V (physicalHeatVector ht x)⟫_ℂ‖
  rw [← hV (physicalHeatVector ht x) (physicalHeatVector ht y),
    ← inner_conj_symm,Complex.norm_conj]

private theorem physicalHeatSmoothedKernel_norm_le_rough_product {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (V : UnitTorusOperator) (x y : UnitTorus) :
    ‖physicalHeatSmoothedKernel ht V (x,y)‖ ≤
      (physicalRoughKernelSupremum ht r V x/r^6)*physicalNonlinearWeight r (dist x y) := by
  have h := (physicalRoughKernelSupremum_le_iff ht hr V x).1
    (le_refl (physicalRoughKernelSupremum ht r V x)) x (Metric.mem_closedBall_self (by positivity)) y
  change r^6*(1+dist x y/r)^16*‖physicalHeatSmoothedKernel ht V (x,y)‖ ≤ _ at h
  unfold physicalNonlinearWeight
  rw [← div_eq_mul_inv,div_div]
  exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm _ (r^6*(1+dist x y/r)^16)] using h)

set_option maxHeartbeats 1300000 in
theorem exists_physicalNonlinearFlowKernel_le {m α : ℝ} (hm : 0 < m)
    (hα₀ : 0 ≤ α) (hα : 2*α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {t r : ℝ} [Fact (0 < (1 : ℝ)/r)] (ht : 0 < t) (hr : 0 < r), r ≤ 1/2 →
      ∀ (V : UnitTorusOperator), (∀ f g, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ) →
      ∀ x y, |physicalNonlinearFlowKernel ht m r α V x y| ≤
        B*r⁻¹^6 * physicalNonlinearWeight r (dist x y) *
          (physicalRoughKernelSupremum ht r V x*physicalRoughKernelSupremum ht r V y) := by
  obtain ⟨B,hB,hH⟩ := exists_physicalNonlinearInnerHeatKernel_le hm hα₀ hα
  obtain ⟨C,hC,hConv⟩ := exists_integral_physicalNonlinearWeight_convolution_le
  refine ⟨B*C^2,by positivity,?_⟩
  intro t r _ ht hr hr₁ V hV x y
  let W (p : UnitTorus × UnitTorus) := physicalNonlinearWeight r (dist p.1 p.2)
  let R (x : UnitTorus) := physicalRoughKernelSupremum ht r V x
  let A (p : UnitTorus × UnitTorus) := (physicalHeatSmoothedKernel ht V p).re
  let H : UnitTorus × UnitTorus → ℝ := uncurry (physicalNonlinearInnerHeatKernel m r α)
  let a := R x/r^6
  let d := R y/r^6
  have hR (u : UnitTorus) : 0 ≤ R u := physicalRoughKernelSupremum_nonneg ht hr V u
  have hA : Continuous A := Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht V)
  have hHC : Continuous H := continuous_physicalNonlinearInnerHeatKernel hr hα
  have hWC : Continuous W := continuous_physicalNonlinearWeight_dist hr
  have hA₁ (u : UnitTorus) : |A (x,u)| ≤ a*W (x,u) :=
    (Complex.abs_re_le_norm _).trans (physicalHeatSmoothedKernel_norm_le_rough_product ht hr V x u)
  have hA₂ (v : UnitTorus) : |A (v,y)| ≤ d*W (v,y) := by
    change |(physicalHeatSmoothedKernel ht V (v,y)).re| ≤ _
    have h := (Complex.abs_re_le_norm _).trans
      ((physicalHeatSmoothedKernel_norm_reverse_of_symmetric ht hV v y).trans_le
        (physicalHeatSmoothedKernel_norm_le_rough_product ht hr V y v))
    simpa only [d,R,W,dist_comm y v] using h
  have hMain := abs_integral_triple_kernel_le volume A H A W hA hHC hA hWC
    (fun p ↦ physicalNonlinearWeight_nonneg r (dist p.1 p.2))
    (div_nonneg (hR x) (by positivity)) (show 0 ≤ B*r⁻¹^2 by positivity)
    (div_nonneg (hR y) (by positivity)) (show 0 ≤ C*r^4 by positivity) x y
    hA₁ (fun p ↦ hH hr hr₁ p.1 p.2) hA₂ (hConv hr)
  refine hMain.trans_eq ?_
  dsimp only [a,d,R,W]
  field_simp [hr.ne'] <;> ring

end FixedMass
