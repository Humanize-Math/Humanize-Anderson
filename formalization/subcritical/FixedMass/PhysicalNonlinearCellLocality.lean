import FixedMass.PhysicalNonlinearCellPartition
import FixedMass.PhysicalNonlinearChainIntegral
import FixedMass.PhysicalNonlinearLocalProduct
import FixedMass.PhysicalHeatKernelUniformComparison

/-! Actual same-region potential comparison for the nonlinear
source-cell integral. The volume powers retain the physical (r^2)
cell amplitude while the locality error is exponentially small. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_physicalNonlinearFlowCellPairing_locality {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {r R : ℝ} [Fact (0 < (1 : ℝ)/r)] (hr : 0 < r), r ≤ 1/2 → 2*Real.pi*r ≤ 1 →
      4*(α*r^2) ≤ 1 → r ≤ R/(32*Real.pi) → ∀ (z : UnitTorus) (S : Set UnitTorus),
      MeasurableSet S → S ⊆ Metric.closedBall z (r/2) → (volume : Measure UnitTorus).real S ≤ r^4 →
      ∀ (U U' : ScreeningPotentialSection Ω) (ω ω' : Ω),
      physicalScreeningGapAt m hm hr δ (U.operator ω) →
      physicalScreeningGapAt m hm hr δ (U'.operator ω') →
      (∀ᵐ w ∂(volume : Measure UnitTorus), w ∈ Metric.closedBall z R → U'.value (ω',w) = U.value (ω,w)) →
      ∀ ψ : C(UnitTorus × UnitTorus, ℝ), ∀ {w : ℝ}, 0 ≤ w →
      (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ w) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := fun p ↦ effectivePotential K (U.operator p)
      let V' := fun p ↦ effectivePotential K (U'.operator p)
      |physicalNonlinearFlowCellPairing ht m r α V ψ S ω -
        physicalNonlinearFlowCellPairing ht m r α V' ψ S ω'| ≤ w*B*r^2*Real.exp (-γ*(R/r)) := by
  obtain ⟨A,γA,hA,hγA,hGlobal⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  obtain ⟨C,γC,hC,hγC,hCompare⟩ := exists_physicalHeatSmoothedKernel_comparison_uniform hm hδ hα
  obtain ⟨D,hD,hHeat⟩ := exists_physicalNonlinearInnerHeatKernel_exponential_le hm hα.le hα'
  let γ := min 1 (min γA γC)
  have hγ : 0 < γ := lt_min (by norm_num) (lt_min hγA hγC)
  have hγA' : γ ≤ γA := (min_le_right _ _).trans (min_le_left _ _)
  have hγC' : γ ≤ γC := (min_le_right _ _).trans (min_le_right _ _)
  have hγ₁ : γ ≤ 1 := min_le_left _ _
  obtain ⟨M,hM,hChain⟩ := exists_integral_physicalNonlinearChain_le (half_pos hγ)
  let A₀ := max A C
  have hA₀ : 0 ≤ A₀ := hA.trans (le_max_left _ _)
  refine ⟨4*A₀^2*D*M,γ/(128*Real.pi),by positivity,by positivity,?_⟩
  intro Ω _ r R _ hr hHalf hπ hTime hRadius z S hS hSball hSvolume U U' ω ω' hGap hGap' hAgree ψ w hw hψ K ht V V'
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let R' := R/(32*Real.pi)
  have hR' : 0 ≤ R' := hr.le.trans hRadius
  have hR'R : R' ≤ R := by
    change R/(32*Real.pi) ≤ R
    have hPi : 1 ≤ 32*Real.pi := by linarith only [Real.two_le_pi]
    have hR : 0 ≤ R := by
      have h := (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).1 (show 0 ≤ R/(32*Real.pi) from hR')
      rwa [zero_mul] at h
    exact (div_le_iff₀ (by positivity)).2 (le_mul_of_one_le_right hR hPi)
  have hr₁ : r ≤ 1 := hHalf.trans (by norm_num)
  let a (x y : UnitTorus) := (physicalHeatSmoothedKernel ht (V ω) (x,y)).re
  let a' (x y : UnitTorus) := (physicalHeatSmoothedKernel ht (V' ω') (x,y)).re
  let b := physicalNonlinearInnerHeatKernel m r α
  let Ca := A₀*r⁻¹^6
  let Db := D*r⁻¹^2
  let E (u : ℝ) := Real.exp (-γ*u)
  have hCa : 0 ≤ Ca := by dsimp only [Ca]; positivity
  have hDb : 0 ≤ Db := by dsimp only [Db]; positivity
  have hExp {d : ℝ} (hd : 0 ≤ d) {g : ℝ} (hg : γ ≤ g) : Real.exp (-g*d) ≤ E d :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hg) hd)
  have ha (x y : UnitTorus) : |a x y| ≤ Ca*E (dist x y/r) := by
    refine (Complex.abs_re_le_norm _).trans ((hGlobal hr hr₁ hπ hTime U ω hGap x y).trans ?_)
    refine mul_le_mul ?_ (hExp (div_nonneg dist_nonneg hr.le) hγA') (Real.exp_nonneg _) hCa
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have ha' (x y : UnitTorus) : |a' x y| ≤ Ca*E (dist x y/r) := by
    refine (Complex.abs_re_le_norm _).trans ((hGlobal hr hr₁ hπ hTime U' ω' hGap' x y).trans ?_)
    refine mul_le_mul ?_ (hExp (div_nonneg dist_nonneg hr.le) hγA') (Real.exp_nonneg _) hCa
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hb (x y : UnitTorus) : |b x y| ≤ Db*E (dist x y/r) := by
    refine (hHeat hr hHalf x y).trans (mul_le_mul_of_nonneg_left ?_ hDb)
    have h := hExp (d := dist x y/r) (div_nonneg dist_nonneg hr.le) (g := 1) hγ₁
    simpa only [neg_mul,one_mul] using h
  have hnear (x y : UnitTorus) (hx : dist x z ≤ R') (hy : dist y z ≤ R') :
      |a x y-a' x y| ≤ Ca*E (R'/r) := by
    dsimp only [a,a']
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ((hCompare hr hr₁ hπ hTime hRadius z x y hx hy
      U U' ω ω' hGap hGap' hAgree).trans ?_)
    refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) ?_ (Real.exp_nonneg _) hCa
    exact (hExp (div_nonneg (hR'.trans hR'R) hr.le) hγC').trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hR'R hr.le) (neg_nonpos.mpr hγ.le)))
  let F (x y : UnitTorus) (p : UnitTorus × UnitTorus) := a x p.1*b p.1 p.2*a p.2 y
  let F' (x y : UnitTorus) (p : UnitTorus × UnitTorus) := a' x p.1*b p.1 p.2*a' p.2 y
  let e (p : UnitTorus × UnitTorus) := Real.exp (-(γ/2)*(dist p.1 p.2/r))
  let G (x y : UnitTorus) (p : UnitTorus × UnitTorus) := e (x,p.1)*e p*e (p.2,y)
  let D₀ := 4*Ca^2*Db*Real.exp (-γ*(R'/(4*r)))
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hXC (x : UnitTorus) : Continuous (fun p : UnitTorus × UnitTorus ↦ (x,p.1)) :=
    continuous_const.prodMk continuous_fst
  have hYC (y : UnitTorus) : Continuous (fun p : UnitTorus × UnitTorus ↦ (p.2,y)) :=
    continuous_snd.prodMk continuous_const
  have hEC : Continuous e :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_dist.div_const _))
  have hEX (x : UnitTorus) : Continuous (fun p : UnitTorus × UnitTorus ↦ e (x,p.1)) :=
    hEC.comp (hXC x)
  have hEY (y : UnitTorus) : Continuous (fun p : UnitTorus × UnitTorus ↦ e (p.2,y)) :=
    hEC.comp (hYC y)
  have hFI (x y : UnitTorus) : Integrable (F x y) ν := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact ((Complex.continuous_re.comp ((continuous_physicalHeatSmoothedKernel ht (V ω)).comp
      (hXC x))).mul (continuous_physicalNonlinearInnerHeatKernel hr hα')).mul
        (Complex.continuous_re.comp ((continuous_physicalHeatSmoothedKernel ht (V ω)).comp
          (hYC y)))
  have hFI' (x y : UnitTorus) : Integrable (F' x y) ν := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact ((Complex.continuous_re.comp ((continuous_physicalHeatSmoothedKernel ht (V' ω')).comp
      (hXC x))).mul (continuous_physicalNonlinearInnerHeatKernel hr hα')).mul
        (Complex.continuous_re.comp ((continuous_physicalHeatSmoothedKernel ht (V' ω')).comp
          (hYC y)))
  have hGA (x y : UnitTorus) : Integrable (G x y) ν := by
    have hGC : Continuous (G x y) := ((hEX x).mul hEC).mul (hEY y)
    exact hGC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPoint (x y : UnitTorus) (hx : x ∈ S) :
      |physicalNonlinearFlowKernel ht m r α (V ω) x y-physicalNonlinearFlowKernel ht m r α (V' ω') x y| ≤
        D₀*(∫ p, G x y p ∂ν) := by
    change |(∫ p, F x y p ∂ν)-(∫ p, F' x y p ∂ν)| ≤ _
    rw [← integral_sub (hFI x y) (hFI' x y),← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono ((hFI x y).sub (hFI' x y)).norm
      ((hGA x y).const_mul D₀) ?_).trans_eq (integral_const_mul D₀ _))
    intro p
    change ‖F x y p-F' x y p‖ ≤ D₀*G x y p
    rw [Real.norm_eq_abs]
    exact nonlinearLocalTripleProduct_abs_sub_le hr hR' hγ hCa hDb a a' a a' b z ha ha' ha ha' hb hnear hnear
      x p.1 p.2 y ((Metric.mem_closedBall.1 (hSball hx)).trans (div_le_div_of_nonneg_right hRadius (by norm_num)))
  let F₀ (p : UnitTorus × UnitTorus) := ψ p*physicalNonlinearFlowKernel ht m r α (V ω) p.1 p.2
  let F₁ (p : UnitTorus × UnitTorus) := ψ p*physicalNonlinearFlowKernel ht m r α (V' ω') p.1 p.2
  have hI₀ : Integrable F₀ ν := integrable_tested_physicalNonlinearFlowKernel ht hr hα' m (V ω) ψ
  have hI₁ : Integrable F₁ ν := integrable_tested_physicalNonlinearFlowKernel ht hr hα' m (V' ω') ψ
  let G₀ (p : UnitTorus × UnitTorus) := w*D₀*(∫ u, G p.1 p.2 u ∂ν)
  have hXG : Measurable (fun p : (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus) ↦ (p.1.1,p.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hYG : Measurable (fun p : (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus) ↦ (p.2.2,p.1.2)) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  have hEM : Measurable e := hEC.measurable
  have hGM : Measurable (fun p : (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus) ↦ G p.1.1 p.1.2 p.2) :=
    ((hEM.comp hXG).mul (hEM.comp measurable_snd)).mul (hEM.comp hYG)
  have he (p : UnitTorus × UnitTorus) : ‖e p‖ ≤ 1 := by
    change ‖Real.exp (-(γ/2)*(dist p.1 p.2/r))‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (div_nonneg dist_nonneg hr.le)
  have hGAll : Integrable (fun p : (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus) ↦
      G p.1.1 p.1.2 p.2) (ν.prod ν) := by
    refine (integrable_const (1:ℝ)).mono' hGM.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [G]
    simp only [norm_mul]
    calc
      _ ≤ (1:ℝ)*1*1 := mul_le_mul (mul_le_mul (he _) (he _) (norm_nonneg _) zero_le_one)
        (he _) (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hGI : Integrable G₀ ν := hGAll.integral_prod_left.const_mul _
  have hJ : ∀ᵐ p ∂ν.restrict (S ×ˢ univ), ‖F₀ p-F₁ p‖ ≤ G₀ p := by
    filter_upwards [ae_restrict_mem (hS.prod MeasurableSet.univ)] with p hp
    simp only [F₀,F₁,← mul_sub,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hψ p.1 hp.1 p.2) (hPoint p.1 p.2 hp.1)
      (abs_nonneg _) hw |>.trans_eq (by dsimp only [G₀]; ring)
  change |(∫ p in S ×ˢ univ, F₀ p ∂ν)-(∫ p in S ×ˢ univ, F₁ p ∂ν)| ≤ _
  rw [← integral_sub hI₀.integrableOn hI₁.integrableOn,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    ((hI₀.sub hI₁).integrableOn.norm) hGI.integrableOn hJ).trans ?_)
  dsimp only [G₀]
  rw [integral_const_mul,← Measure.restrict_prod_eq_prod_univ]
  have hGP : Integrable (fun p : UnitTorus × UnitTorus ↦ ∫ u, G p.1 p.2 u ∂ν)
      ((volume : Measure UnitTorus).restrict S |>.prod volume) := by
    have h := hGAll.integral_prod_left
    rw [Measure.restrict_prod_eq_prod_univ]
    exact h.integrableOn
  rw [integral_prod _ hGP]
  have hMom : (∫ x in S, ∫ y : UnitTorus, ∫ u, G x y u ∂ν) ≤ ∫ _ in S, M*r^12 :=
    integral_mono hGP.integral_prod_left (integrable_const _) (hChain hr hr₁)
  rw [setIntegral_const,smul_eq_mul] at hMom
  refine (mul_le_mul_of_nonneg_left (hMom.trans
    (mul_le_mul_of_nonneg_right hSvolume (show 0 ≤ M*r^12 by positivity))) (mul_nonneg hw hD₀)).trans_eq ?_
  dsimp only [D₀,Ca,Db,R',γ]
  have hExp' : -(min 1 (min γA γC))*(R/(32*Real.pi)/(4*r)) =
      -(min 1 (min γA γC)/(128*Real.pi))*(R/r) := by
    field_simp [Real.pi_ne_zero,hr.ne'] <;> ring_nf <;> simp
  rw [hExp']
  field_simp [hr.ne'] <;> ring

end FixedMass
