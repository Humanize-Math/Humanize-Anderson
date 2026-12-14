import FixedMass.RareRoughProfileExponential
import FixedMass.RareWeakLimitTesting

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2600000 in
theorem exists_rareRoughProfile_compact_source_exterior
    {C γ R : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) (hR : 0 ≤ R) (k : RareWeakPDETest)
    (hSupport : ∀ x ∉ closedBall (0:Coordinates 4) R, k.value x = 0) :
    ∃ B ≥ 0, ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      ∀ (T : Coordinates 4 × Coordinates 4 → ℂ) (v : EuclideanRealL2), Measurable T →
      (∀ x y, ‖T (x,y)‖ ≤ C*η⁻¹^6*Real.exp (-(γ*(dist x y/η)))) →
      (⇑v =ᵐ[volume] (fun x ↦ (∫ y,T (x,y)*(k.asLp y:ℂ)).re)) →
      ∀ {d : ℝ}, 0 < d →
        (∫ x in (closedBall (0:Coordinates 4) (R+d))ᶜ, (v x)^2) ≤
          (B*η⁻¹^6*Real.exp (-(γ*d/(2*η))))^2 := by
  let z := k.value
  let K := ∫ y,‖z y‖
  have hK : 0 ≤ K := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hk : Integrable z := k.smooth.continuous.integrable_of_hasCompactSupport k.compact
  have hz : ⇑k.asLp =ᵐ[volume] z := MemLp.coeFn_toLp _
  let D := ∫ x : Coordinates 4, Real.exp (-(γ*‖x‖))
  have hD : 0 ≤ D := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hDI : Integrable (fun x : Coordinates 4 ↦ Real.exp (-(γ*‖x‖))) := by
    obtain ⟨_,_,h⟩ := exists_rareRoughProfile_exp_row_integral_le hγ
    simpa only [dist_zero_left,div_one] using (h (η := 1) zero_lt_one 0).1
  let B := C*K*Real.exp (γ*R/2)*Real.sqrt D
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B,hB,?_⟩
  intro η hη hη₁ T v hT hDecay hv d hd
  let E := (closedBall (0:Coordinates 4) (R+d))ᶜ
  let S := C*K*Real.exp (γ*R/2)*η⁻¹^6*Real.exp (-(γ*d/(2*η)))
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hV : ⇑v =ᵐ[volume] (fun x ↦ (∫ y,T (x,y)*(z y:ℂ)).re) := by
    refine hv.trans (.of_forall fun x ↦ congrArg Complex.re ?_)
    exact integral_congr_ae (hz.mono fun y hy ↦ congrArg (fun a : ℝ ↦ T (x,y)*(a:ℂ)) hy)
  have hBound (x : Coordinates 4) (hx : x ∈ E) :
      ‖∫ y,T (x,y)*(z y:ℂ)‖ ≤ S*Real.exp (-(γ*‖x‖/2)) := by
    have hx' : R+d ≤ ‖x‖ := by
      exact (lt_of_not_ge (fun h ↦ hx (by rwa [mem_closedBall,dist_zero_right]))).le
    let H := C*Real.exp (γ*R/2)*η⁻¹^6*Real.exp (-(γ*d/(2*η)))*Real.exp (-(γ*‖x‖/2))
    have hDom (y : Coordinates 4) : ‖T (x,y)*(z y:ℂ)‖ ≤ H*‖z y‖ := by
      by_cases hy : y ∈ closedBall (0:Coordinates 4) R
      · have hy' : ‖y‖ ≤ R := by rwa [mem_closedBall,dist_zero_right] at hy
        have hdist : ‖x‖-R ≤ dist x y := by
          have hh := dist_triangle x y (0:Coordinates 4)
          rw [dist_zero_right,dist_zero_right] at hh
          linarith only [hh,hy']
        have hS₀ : 0 ≤ ‖x‖-R := by linarith only [hx',hd]
        have hηD : ‖x‖-R ≤ (‖x‖-R)/η := le_div_self hS₀ hη hη₁
        have hSmall : d/η ≤ dist x y/η :=
          div_le_div_of_nonneg_right (by linarith only [hx',hdist]) hη.le
        have hFar : ‖x‖-R ≤ dist x y/η := hηD.trans (div_le_div_of_nonneg_right hdist hη.le)
        have hExp : Real.exp (-(γ*(dist x y/η))) ≤
            Real.exp (γ*R/2)*Real.exp (-(γ*d/(2*η)))*Real.exp (-(γ*‖x‖/2)) := by
          rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
          have h₁ := mul_le_mul_of_nonneg_left hSmall hγ.le
          have h₂ := mul_le_mul_of_nonneg_left hFar hγ.le
          rw [show γ*d/(2*η) = (γ*(d/η))/2 by ring]
          linarith only [h₁,h₂]
        rw [norm_mul,Complex.norm_real]
        refine mul_le_mul_of_nonneg_right ((hDecay x y).trans ?_) (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq (by dsimp only [H]; ring)
      · rw [show z y = 0 from hSupport y hy,Complex.ofReal_zero,mul_zero,norm_zero,norm_zero,mul_zero]
    have hHm : Measurable (fun y ↦ T (x,y)*(z y:ℂ)) :=
      (hT.comp (measurable_const.prodMk measurable_id)).mul (Complex.continuous_ofReal.measurable.comp k.smooth.continuous.measurable)
    have hI : Integrable (fun y ↦ T (x,y)*(z y:ℂ)) :=
      (hk.norm.const_mul H).mono' hHm.aestronglyMeasurable (.of_forall hDom)
    exact ((norm_integral_le_integral_norm _).trans
      (integral_mono hI.norm (hk.norm.const_mul H) hDom)).trans_eq (by
        rw [integral_const_mul]
        dsimp only [K,H,S]
        ring)
  have hI₀ : Integrable (fun x : Coordinates 4 ↦ S^2*Real.exp (-(γ*‖x‖))) := hDI.const_mul _
  have hNorm : ∀ᵐ x ∂(volume.restrict E : Measure (Coordinates 4)),
      (v x)^2 ≤ S^2*Real.exp (-(γ*‖x‖)) := by
    filter_upwards [ae_restrict_of_ae hV,ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx hx'
    have hh := (Complex.abs_re_le_norm (∫ y,T (x,y)*(z y:ℂ))).trans (hBound x hx')
    have h := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,mul_pow,← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(-(γ*‖x‖/2)) = -(γ*‖x‖) by push_cast; ring] at h
    rw [hx]
    exact h
  change (∫ x in E,(v x)^2) ≤ _
  calc
    _ ≤ ∫ x in E,S^2*Real.exp (-(γ*‖x‖)) :=
      integral_mono_ae (rareEuclideanL2_integrable_sq v).restrict hI₀.restrict hNorm
    _ ≤ ∫ x,S^2*Real.exp (-(γ*‖x‖)) := setIntegral_le_integral hI₀
      (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    _ = _ := by
      rw [integral_const_mul]
      dsimp only [B,S]
      rw [show (C*K*Real.exp (γ*R/2)*Real.sqrt D*η⁻¹^6*Real.exp (-(γ*d/(2*η))))^2 =
        (Real.sqrt D)^2*(C*K*Real.exp (γ*R/2)*η⁻¹^6*Real.exp (-(γ*d/(2*η))))^2 by ring,
        Real.sq_sqrt hD]
      change S^2*D = D*S^2
      exact mul_comm _ _

end FixedMass
