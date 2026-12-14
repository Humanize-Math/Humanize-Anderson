import FixedMass.PhysicalMarkedInitialQuadraticMoments
import FixedMass.PhysicalInitialClampedMeanForm
import FixedMass.PhysicalMeanDiagonalProjection

/-! The initial marked mean shape after its diagonal heat mass is
removed is of quadratic order, including the deterministic counterterm. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalHeatSmoothedKernel_one_eq {t : ℝ} (ht : 0 < t) (x y : UnitTorus) :
    physicalHeatSmoothedKernel ht 1 (x,y) = (compactTorusHeat4 1 (t+t) (x-y) : ℂ) := by
  change ⟪physicalHeatVector ht x,physicalHeatVector ht y⟫_ℂ = _
  rw [L2.inner_def,← compactTorusHeat4_semigroup 1 ht ht x y,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [eventuallyEq_physicalHeatVector ht x,eventuallyEq_physicalHeatVector ht y] with z hx hy
  rw [hx,hy]
  change ⟪(compactTorusHeat4 1 t (x-z):ℂ),(compactTorusHeat4 1 t (y-z):ℂ)⟫_ℂ = _
  rw [← neg_sub z y,compactTorusHeat4_even,RCLike.inner_apply]
  simp only [Complex.ofReal_mul,Complex.conj_ofReal,mul_comm]

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 3000 in
theorem UnitTorusMollifier.exists_initialMarkedMean_remove_diagonal_le (φ : UnitTorusMollifier)
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε), 0 < strength → ε < 1 → ε*(2*(φ.radius+3)) < 1 →
      B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 2*((1+α)*(c*ε)^2) ≤ 1 →
      let r := c*ε
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r^2) hm (pow_pos (mul_pos hc hε) 2)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let F (y : UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator ω)) (0,y) ∂P
      (∫ y,uvScaledRelativeWeight r 8 y*‖F y-(∫ z,F z)*(compactTorusHeat4 1 ((α*r^2)+(α*r^2)) y:ℂ)‖) ≤
        C*((coupling strength ε+r^2*|counterterm|)^2+r^2*|counterterm|) := by
  obtain ⟨A,γ,hA,hγ,hQ⟩ := φ.exists_eLpNorm_initialMarkedQuadratic_le hm hδ hδsmall hα hc
  let κ := 3*γ/2
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  obtain ⟨B,hB,hHeat⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα hκ
  obtain ⟨D,hD,hCut⟩ := exists_norm_weighted_cutoffGreen_physicalHeatVector_le hm hα hκ
  obtain ⟨E,hE,hMass⟩ := exists_unitHaar_lintegral_weight_exp_distance_le hγ 8
  obtain ⟨S,hS,hDiag⟩ := compactTorusHeat4_scaled_weighted 8
  let C₀ := A+2*B*D
  let C₁ := 1+S*(1+Real.sqrt (2*α))^8
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₁*C₀*E,by positivity,?_⟩
  intro Ω _ P _ W Bclamp ε strength counterterm hCl hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hTime r U K ht F
  have hr : 0 < r := mul_pos hc hε
  let t := α*r^2
  let β := coupling strength ε+r^2*|counterterm|
  let b := β^2+r^2*|counterterm|
  let L (y : UnitTorus) := physicalHeatSmoothedKernel ht K (0,y)
  let Q (ω : Ω) := effectiveMarked K (U.operator ω)-1-U.operator ω*K-K*U.operator ω
  let G (y : UnitTorus) := (-2*counterterm:ℝ)*L y+∫ ω,physicalHeatSmoothedKernel ht (Q ω) (0,y) ∂P
  have hT : 2*t ≤ 1 := by
    change 2*(α*r^2) ≤ 1
    change 2*((1+α)*r^2) ≤ 1 at hTime
    nlinarith only [hTime,sq_nonneg r]
  have hτ : 0 < r^2 := sq_pos_of_pos hr
  have ht₂ : 0 < t+t := add_pos ht ht
  have hQm (f : UnitTorusL2) : Measurable (fun ω => Q ω f) :=
    letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
    ((((U.measurable_effectiveAction m (r^2) hm hτ f).snd.fst).sub measurable_const).sub
      (U.operator_measurable (K f))).sub (K.measurable.comp (U.operator_measurable f))
  have hGm : Measurable G := by
    let M (p : UnitTorus × Ω) := physicalHeatSmoothedKernel ht (Q p.2) (0,p.1)
    have hM : Measurable M := by
      change Measurable ((fun p : (UnitTorus × UnitTorus) × Ω => physicalHeatSmoothedKernel ht (Q p.2) p.1) ∘
        (fun p : UnitTorus × Ω => ((0,p.1),p.2)))
      exact (measurable_physicalHeatKernelField ht Q hQm).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    exact (((continuous_physicalHeatSmoothedKernel ht K).comp (continuous_const.prodMk continuous_id)).measurable.const_mul _).add
      hM.stronglyMeasurable.integral_prod_right'.measurable
  have hL (y : UnitTorus) : ‖L y‖ ≤ (B*D)*r⁻¹^2*Real.exp (-γ*(dist y 0/r)) := by
    let T (u : UnitTorus) := screeningDistanceWeight u r κ
    let M (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight (T u))
    let X (u : UnitTorus) := physicalHeatVector ht u
    have hB₀ : ‖M 0 (X 0)‖ ≤ B*r⁻¹^2 := by
      simpa only [M,T,X,restrictedTorusL2_univ] using hHeat hr hr₁ hT 0 univ MeasurableSet.univ
    have hD₀ : ‖M y (K (X y))‖ ≤ D := hCut hr hr₁ hTime y
    have h := norm_inner_radial_weight_le hr hr₁ hκ (0:UnitTorus) y (X 0) (K (X y))
    change ‖L y‖ ≤ Real.exp (-(κ/r)*(2*dist (0:UnitTorus) y/3))*‖M 0 (X 0)‖*‖M y (K (X y))‖ at h
    have hExp : -(κ/r)*(2*dist (0:UnitTorus) y/3) = -γ*(dist y 0/r) := by
      rw [dist_comm (0:UnitTorus) y]
      dsimp only [κ]
      ring
    rw [hExp] at h
    exact (h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hB₀ (Real.exp_nonneg _)) hD₀ (norm_nonneg _) (by positivity))).trans_eq
      (by ring)
  have hG (y : UnitTorus) : ‖G y‖ ≤ C₀*r⁻¹^4*b*Real.exp (-γ*(dist y 0/r)) := by
    have h := hQ W hCl hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hTime (0:UnitTorus) y 1 Nat.one_pos
    change eLpNorm (fun ω => physicalHeatSmoothedKernel ht (Q ω) (0,y)) (1:ℕ) P ≤ _ at h
    simp only [Nat.cast_one,mul_one,dist_comm (0:UnitTorus) y,eLpNorm_one_eq_lintegral_enorm] at h
    have hQ₁ : ‖∫ ω,physicalHeatSmoothedKernel ht (Q ω) (0,y) ∂P‖ ≤
        A*r⁻¹^4*β^2*Real.exp (-γ*(dist y 0/r)) := by
      have h' := (enorm_integral_le_lintegral_enorm (μ := P)
        (fun ω => physicalHeatSmoothedKernel ht (Q ω) (0,y))).trans h
      rw [← ofReal_norm_eq_enorm] at h'
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'
    have hL₁ : ‖(-2*counterterm:ℝ)*L y‖ ≤ (2*B*D)*r⁻¹^4*(r^2*|counterterm|)*Real.exp (-γ*(dist y 0/r)) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ) ≤ 0),neg_neg]
      exact (mul_le_mul_of_nonneg_left (hL y) (by positivity)).trans_eq (by field_simp [hr.ne'] <;> ring)
    unfold G
    refine ((norm_add_le _ _).trans (add_le_add hL₁ hQ₁)).trans ?_
    dsimp only [C₀,b]
    have hExp : 0 ≤ r⁻¹^4*Real.exp (-γ*(dist y 0/r)) := by positivity
    have hExtra : 0 ≤ (A*(r^2*|counterterm|)+2*B*D*β^2)*(r⁻¹^4*Real.exp (-γ*(dist y 0/r))) := by positivity
    nlinarith only [hExtra]
  have hGi : Integrable G := (integrable_const (C₀*r⁻¹^4*b)).mono' hGm.aestronglyMeasurable (.of_forall fun y =>
    (hG y).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (div_nonneg dist_nonneg hr.le)))))
  have hF (y : UnitTorus) : F y = (1:ℂ)*(compactTorusHeat4 1 (t+t) y:ℂ)+G y := by
    let X := physicalHeatVector ht (0:UnitTorus)
    let Y := physicalHeatVector ht y
    let A (ω : Ω) := U.operator ω
    have hLine₀ : (∫ ω,physicalHeatSmoothedKernel ht (A ω*K) (0,y) ∂P) = (-counterterm:ℝ)*L y :=
      integral_clampedScreeningInitial_kernelPair φ W hCl hε strength counterterm X (K Y)
    have hLine₁ : (∫ ω,physicalHeatSmoothedKernel ht (K*A ω) (0,y) ∂P) = (-counterterm:ℝ)*L y := by
      change (∫ ω,⟪X,K (A ω Y)⟫_ℂ ∂P) = (-counterterm:ℝ)*⟪X,K Y⟫_ℂ
      have hEq (u : UnitTorusL2) : ⟪X,K u⟫_ℂ = ⟪K X,u⟫_ℂ := (cutoffGreen_inner_symmetric hm hτ X u).symm
      simp_rw [hEq]
      exact integral_clampedScreeningInitial_kernelPair φ W hCl hε strength counterterm (K X) Y
    have hKer (M : Ω → UnitTorusOperator) (hM : Measurable (fun ω => M ω Y)) {D : ℝ}
        (hD : ∀ ω, ‖M ω‖ ≤ D) : Integrable (fun ω => physicalHeatSmoothedKernel ht (M ω) (0,y)) P := by
      refine (integrable_const (‖X‖*D*‖Y‖)).mono' ((innerSL ℂ X).measurable.comp hM).aestronglyMeasurable
        (.of_forall fun ω => ?_)
      exact (kernelPair_norm_le (M ω) X Y).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hD ω) (norm_nonneg _)) (norm_nonneg _))
    have hAK (ω : Ω) : ‖A ω*K‖ ≤ U.bound*‖K‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (U.operator_norm_le ω) (norm_nonneg _))
    have hKA (ω : Ω) : ‖K*A ω‖ ≤ ‖K‖*U.bound := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (U.operator_norm_le ω) (norm_nonneg _))
    have hQi : Integrable (fun ω => physicalHeatSmoothedKernel ht (Q ω) (0,y)) P := by
      have h := hQ W hCl hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hTime (0:UnitTorus) y 1 Nat.one_pos
      exact memLp_one_iff_integrable.mp ⟨(measurable_kernelPair hQm X Y).aestronglyMeasurable,
        by simpa only [Nat.cast_one] using h.trans_lt ENNReal.ofReal_lt_top⟩
    have hSplit (ω : Ω) : physicalHeatSmoothedKernel ht (effectiveMarked K (A ω)) (0,y) =
        physicalHeatSmoothedKernel ht 1 (0,y)+physicalHeatSmoothedKernel ht (A ω*K) (0,y)+
          physicalHeatSmoothedKernel ht (K*A ω) (0,y)+physicalHeatSmoothedKernel ht (Q ω) (0,y) := by
      have h : effectiveMarked K (A ω) = 1+A ω*K+K*A ω+Q ω := by dsimp only [Q,A]; noncomm_ring
      rw [h]
      simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,inner_add_right]
    change (∫ ω,physicalHeatSmoothedKernel ht (effectiveMarked K (A ω)) (0,y) ∂P) = _
    simp only [hSplit]
    let Z := physicalHeatSmoothedKernel ht (1 : UnitTorusOperator) (0,y)
    have hAi := hKer (fun ω => A ω*K) (U.operator_measurable (K Y)) hAK
    have hKi := hKer (fun ω => K*A ω) (K.measurable.comp (U.operator_measurable Y)) hKA
    have hZi : Integrable (fun _ : Ω => Z) P := integrable_const Z
    refine (integral_add ((hZi.add hAi).add hKi) hQi).trans ?_
    refine (congrArg (· + (∫ ω,physicalHeatSmoothedKernel ht (Q ω) (0,y) ∂P))
      (integral_add (hZi.add hAi) hKi)).trans ?_
    refine (congrArg (fun w : ℂ => w+(∫ ω,physicalHeatSmoothedKernel ht (K*A ω) (0,y) ∂P)+
      (∫ ω,physicalHeatSmoothedKernel ht (Q ω) (0,y) ∂P)) (integral_add hZi hAi)).trans ?_
    change (∫ _ : Ω,physicalHeatSmoothedKernel ht 1 (0,y) ∂P)+
      (∫ ω,physicalHeatSmoothedKernel ht (A ω*K) (0,y) ∂P)+
      (∫ ω,physicalHeatSmoothedKernel ht (K*A ω) (0,y) ∂P)+
      (∫ ω,physicalHeatSmoothedKernel ht (Q ω) (0,y) ∂P) = _
    rw [hLine₀,hLine₁,integral_const,measureReal_univ_eq_one,one_smul,physicalHeatSmoothedKernel_one_eq,
      zero_sub,compactTorusHeat4_even]
    dsimp only [G]
    push_cast
    ring
  let w := uvScaledRelativeWeight (L := 1) r 8
  have hw (y : UnitTorus) : 0 ≤ w y := zero_le_one.trans (uvScaledRelativeWeight_one_le hr 8 y)
  have hwC := uvScaledRelativeWeight_continuous r 8 1
  have hGG := relativeMean_remove_diagonal_le hr ht₂ 8 hGi (1:ℂ) hF
  have hWeight : 1+∫ y,w y*compactTorusHeat4 1 (t+t) y ≤ C₁ := by
    have hSq : Real.sqrt (t+t)/r = Real.sqrt (2*α) := by
      rw [show t+t=(2*α)*r^2 by dsimp only [t]; ring,Real.sqrt_mul (by positivity),Real.sqrt_sq hr.le,
        mul_div_cancel_right₀ _ hr.ne']
    apply add_le_add_left
    simpa only [w,C₁,hSq] using (hDiag hr ht₂)
  let Y (y : UnitTorus) := w y*Real.exp (-γ*(dist y 0/r))
  have hYc : Continuous Y := hwC.mul (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.dist continuous_const).div_const r)))
  have hYi : Integrable Y := hYc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hY₀ (y : UnitTorus) : 0 ≤ Y y := mul_nonneg (hw y) (Real.exp_nonneg _)
  have hYLe : (∫ y,Y y) ≤ E*r^4 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hY₀) hYc.measurable.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hMass hr)
  have hGWi : Integrable (fun y => w y*‖G y‖) := by
    have hC : 0 ≤ C₀*r⁻¹^4*b := by positivity
    refine (hYi.const_mul (C₀*r⁻¹^4*b)).mono' (hwC.measurable.aestronglyMeasurable.mul hGi.norm.aestronglyMeasurable) ?_
    exact .of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (hw y) (norm_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (hG y) (hw y)).trans_eq (by dsimp only [Y]; ring)
  have hGLe : (∫ y,w y*‖G y‖) ≤ C₀*E*b := by
    calc
      _ ≤ ∫ y,(C₀*r⁻¹^4*b)*Y y := integral_mono hGWi (hYi.const_mul _)
        (fun y => (mul_le_mul_of_nonneg_left (hG y) (hw y)).trans_eq (by dsimp only [Y]; ring))
      _ ≤ (C₀*r⁻¹^4*b)*(E*r^4) := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hYLe (by positivity)
      _ = _ := by field_simp [hr.ne'] <;> ring
  exact hGG.trans ((mul_le_mul hWeight hGLe (integral_nonneg (fun y => mul_nonneg (hw y) (norm_nonneg _))) hC₁).trans_eq
    (by change C₁*(C₀*E*b) = C₁*C₀*E*b; ring))

end FixedMass
