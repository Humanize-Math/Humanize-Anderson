import FixedMass.PhysicalMarkedFlowKernel
import FixedMass.PhysicalRoughGapMoments

/-! The continuous marked insertion has the inverse-fourth envelope
with one rough factor, from the ordinary leg of each contraction. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedFlowEnvelope {t : ℝ} (ht : 0 < t) (m r α : ℝ) (V J : UnitTorusOperator)
    (x y : UnitTorus) : ℝ :=
  r^4*(1+dist x y/r)^16*physicalMarkedFlowKernel ht m r α V J x y

theorem measurable_physicalMarkedFlowEnvelope_joint {Ω : Type*} [MeasurableSpace Ω] {t : ℝ}
    (ht : 0 < t) (m r α : ℝ) (V J : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hJ : ∀ f, Measurable (fun ω ↦ J ω f)) :
    Measurable (fun p : (UnitTorus × UnitTorus) × Ω ↦
      physicalMarkedFlowEnvelope ht m r α (V p.2) (J p.2) p.1.1 p.1.2) := by
  let F (p : (UnitTorus × UnitTorus) × Ω) := physicalMarkedFlowKernel ht m r α (V p.2) (J p.2) p.1.1 p.1.2
  let a (p : UnitTorus × UnitTorus) := r^4*(1+dist p.1 p.2/r)^16
  have ha : Continuous a := continuous_const.mul ((continuous_const.add (continuous_dist.div_const _)).pow _)
  change Measurable (fun p : (UnitTorus × UnitTorus) × Ω ↦ (a ∘ Prod.fst) p*F p)
  exact (ha.measurable.comp measurable_fst).mul (measurable_physicalMarkedFlowKernel ht m r α V J hV hJ)

set_option maxHeartbeats 1300000 in
theorem exists_abs_physicalMarkedFlowEnvelope_le_rough {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {r : ℝ}
      [Fact (0 < (1 : ℝ)/r)] (hr : 0 < r), r ≤ 1/2 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) → ∀ x y : UnitTorus,
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := effectivePotential K (U.operator ω)
      let J := effectiveMarked K (U.operator ω)
      |physicalMarkedFlowEnvelope ht m r α V J x y| ≤
        B*(physicalRoughKernelSupremum ht r V x+physicalRoughKernelSupremum ht r V y) := by
  obtain ⟨Cγ,γ,hCγ,hγ,hDecay⟩ := exists_physicalHeatSmoothedMarkedKernel_exponential_decay hm hδ hα
  obtain ⟨B,hB,hH⟩ := exists_physicalNonlinearInnerHeatKernel_le hm hα.le hα'
  obtain ⟨C,hC,hConv⟩ := exists_integral_physicalNonlinearWeight_convolution_le
  let J₀ := Cγ*(1+(16+1)/γ)^16
  have hJ₀ : 0 ≤ J₀ := by dsimp only [J₀]; positivity
  let C₀ := B*C^2*J₀
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀,hC₀,?_⟩
  intro Ω _ r _ hr hr₁ hπ hTime U ω hGap x y K ht V J
  let R (x : UnitTorus) := physicalRoughKernelSupremum ht r V x
  let F (p : UnitTorus × UnitTorus) := (physicalHeatSmoothedKernel ht V p).re
  let G (p : UnitTorus × UnitTorus) := (physicalHeatSmoothedKernel ht J p).re
  let H : UnitTorus × UnitTorus → ℝ := uncurry (physicalNonlinearInnerHeatKernel m r α)
  let W (p : UnitTorus × UnitTorus) := physicalNonlinearWeight r (dist p.1 p.2)
  have hR₀ (x : UnitTorus) : 0 ≤ R x := physicalRoughKernelSupremum_nonneg ht hr V x
  have hF : Continuous F := Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht V)
  have hG : Continuous G := Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht J)
  have hHc : Continuous H := continuous_physicalNonlinearInnerHeatKernel hr hα'
  have hW : Continuous W := continuous_physicalNonlinearWeight_dist hr
  have hW₀ (p : UnitTorus × UnitTorus) : 0 ≤ W p := physicalNonlinearWeight_nonneg r (dist p.1 p.2)
  have hExplicit (x y : UnitTorus) : ‖physicalHeatSmoothedKernel ht V (x,y)‖ ≤ (R x/r^6)*W (x,y) := by
    have h := (physicalRoughKernelSupremum_le_iff ht hr V x).1 (le_refl (R x))
      x (Metric.mem_closedBall_self (by positivity)) y
    change r^6*(1+dist x y/r)^16*‖physicalHeatSmoothedKernel ht V (x,y)‖ ≤ R x at h
    change _ ≤ (R x/r^6)*((1+dist x y/r)^16)⁻¹
    rw [← div_eq_mul_inv,div_div]
    exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm _ (r^6*(1+dist x y/r)^16)] using h)
  have hInv := screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2) (div_pos hδ (sq_pos_of_pos hr))
    (U.operator ω) (U.operator_inner_symmetric ω) hGap
  have hSym : ∀ f g, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ :=
    effectivePotential_inner_symmetric hm (pow_pos hr 2) hInv (U.operator_inner_symmetric ω)
  have hFlip (x y : UnitTorus) : ‖physicalHeatSmoothedKernel ht V (x,y)‖ =
      ‖physicalHeatSmoothedKernel ht V (y,x)‖ := by
    change ‖⟪physicalHeatVector ht x,V (physicalHeatVector ht y)⟫_ℂ‖ =
      ‖⟪physicalHeatVector ht y,V (physicalHeatVector ht x)⟫_ℂ‖
    rw [← hSym (physicalHeatVector ht x) (physicalHeatVector ht y),← inner_conj_symm,Complex.norm_conj]
  have hF₁ (x y : UnitTorus) : |F (x,y)| ≤ (R x/r^6)*W (x,y) :=
    (Complex.abs_re_le_norm _).trans (hExplicit x y)
  have hF₂ (x y : UnitTorus) : |F (x,y)| ≤ (R y/r^6)*W (x,y) := by
    refine (Complex.abs_re_le_norm _).trans ((hFlip x y).trans_le ?_)
    simpa only [W,dist_comm y x] using hExplicit y x
  have hGB (x y : UnitTorus) : |G (x,y)| ≤ (J₀*r⁻¹^4)*W (x,y) := by
    let d := dist x y/r
    have hd : 0 ≤ d := div_nonneg dist_nonneg hr.le
    have hPoly : (1+d)^16 ≤ (1+(16+1)/γ)^16*Real.exp (γ*d) := by
      simpa only [Nat.cast_ofNat] using one_add_pow_le_scaled_exp hγ hd 16
    have hP := mul_le_mul_of_nonneg_right hPoly (Real.exp_nonneg (-(γ*d)))
    rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at hP
    have hExp : Real.exp (-(γ*d)) ≤ (1+(16+1)/γ)^16*W (x,y) := by
      change _ ≤ (1+(16+1)/γ)^16*((1+d)^16)⁻¹
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hP)
    have hD : ‖physicalHeatSmoothedKernel ht J (x,y)‖ ≤ Cγ*r⁻¹^4*Real.exp (-(γ*d)) := by
      simpa only [d,neg_mul] using hDecay hr (hr₁.trans (by norm_num)) hπ hTime U ω hGap x y
    refine (Complex.abs_re_le_norm _).trans (hD.trans ?_)
    exact (mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq (by dsimp only [J₀]; ring)
  have hFirst := abs_integral_triple_kernel_le volume G H F W hG hHc hF hW hW₀
    (show 0 ≤ J₀*r⁻¹^4 by positivity) (show 0 ≤ B*r⁻¹^2 by positivity)
    (div_nonneg (hR₀ y) (by positivity)) (show 0 ≤ C*r^4 by positivity) x y
    (hGB x) (fun p ↦ hH hr hr₁ p.1 p.2) (fun z => hF₂ z y) (hConv hr)
  have hSecond := abs_integral_triple_kernel_le volume F H G W hF hHc hG hW hW₀
    (div_nonneg (hR₀ x) (by positivity)) (show 0 ≤ B*r⁻¹^2 by positivity)
    (show 0 ≤ J₀*r⁻¹^4 by positivity) (show 0 ≤ C*r^4 by positivity) x y
    (hF₁ x) (fun p ↦ hH hr hr₁ p.1 p.2) (fun z => hGB z y) (hConv hr)
  have hKernel : |physicalMarkedFlowKernel ht m r α V J x y| ≤ C₀*r⁻¹^4*W (x,y)*(R x+R y) := by
    rw [physicalMarkedFlowKernel]
    refine (abs_add_le ..).trans ((add_le_add hFirst hSecond).trans_eq ?_)
    dsimp only [C₀]
    field_simp [hr.ne']
    ring
  let a := r^4*(1+dist x y/r)^16
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  change |a*physicalMarkedFlowKernel ht m r α V J x y| ≤ C₀*(R x+R y)
  rw [abs_mul,abs_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_left hKernel ha).trans_eq ?_
  dsimp only [a,W,physicalNonlinearWeight]
  have hPow : 0 < (1+dist x y/r)^16 := by positivity
  field_simp [hr.ne',hPow.ne']
  ring

end FixedMass
