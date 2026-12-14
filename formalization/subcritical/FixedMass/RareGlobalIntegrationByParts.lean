import FixedMass.RareKatoWeak
import FixedMass.RareSmoothApproximation

/-! Global integration by parts for smooth L² functions with L²
directional derivatives, using expanding compact cutoffs. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

private def rareUnitBump : ContDiffBump (0 : Coordinates 4) :=
  ⟨1,2,by norm_num,by norm_num⟩

def rareCutoffScale (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹

def rareExpandingCutoff (n : ℕ) (x : Coordinates 4) : ℝ :=
  rareUnitBump (rareCutoffScale n • x)

theorem rareCutoffScale_pos (n : ℕ) : 0 < rareCutoffScale n := by
  dsimp [rareCutoffScale]
  positivity

theorem rareCutoffScale_le_one (n : ℕ) : rareCutoffScale n ≤ 1 := by
  dsimp only [rareCutoffScale]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))

theorem rareCutoffScale_tendsto : Tendsto rareCutoffScale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem rareExpandingCutoff_contDiff (n : ℕ) : ContDiff ℝ ∞ (rareExpandingCutoff n) :=
  rareUnitBump.contDiff.comp (contDiff_const.smul contDiff_id)

theorem rareExpandingCutoff_nonneg (n : ℕ) (x : Coordinates 4) : 0 ≤ rareExpandingCutoff n x :=
  rareUnitBump.nonneg

theorem rareExpandingCutoff_compact (n : ℕ) : HasCompactSupport (rareExpandingCutoff n) := by
  refine (isCompact_closedBall (0 : Coordinates 4) (2*((n : ℝ)+1))).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ isClosed_closedBall)
  intro x hx
  have h : rareCutoffScale n • x ∈ support (⇑rareUnitBump) := hx
  rw [rareUnitBump.support_eq,mem_ball,dist_zero_right,norm_smul,
    Real.norm_of_nonneg (rareCutoffScale_pos n).le] at h
  change ((n : ℝ)+1)⁻¹*‖x‖ < 2 at h
  have h' : ‖x‖/((n : ℝ)+1) < 2 := by rw [div_eq_inv_mul]; exact h
  exact mem_closedBall.mpr (by rw [dist_zero_right]; exact (div_lt_iff₀ (by positivity)).1 h' |>.le)

theorem rareExpandingCutoff_abs_le (n : ℕ) (x : Coordinates 4) :
    ‖rareExpandingCutoff n x‖ ≤ 1 := by
  rw [rareExpandingCutoff,Real.norm_of_nonneg rareUnitBump.nonneg]
  exact rareUnitBump.le_one

theorem rareExpandingCutoff_tendsto (x : Coordinates 4) :
    Tendsto (fun n => rareExpandingCutoff n x) atTop (𝓝 1) := by
  have h := (rareCutoffScale_tendsto.smul_const x).norm
  rw [zero_smul,norm_zero] at h
  refine tendsto_const_nhds.congr' ((h.eventually (Iio_mem_nhds zero_lt_one)).mono fun n hn => ?_)
  symm
  apply rareUnitBump.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact (show ‖rareCutoffScale n • x‖ < 1 from hn).le

theorem rareExpandingCutoff_directional_bound (d : Coordinates 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖rareDirectionalDerivative d (rareExpandingCutoff n) x‖ ≤
      C*rareCutoffScale n := by
  let ψ : Coordinates 4 → ℝ := rareUnitBump
  let P := rareDirectionalDerivative d ψ
  have hψ : ContDiff ℝ ∞ ψ := rareUnitBump.contDiff
  have hP : Continuous P := (rareDirectionalDerivative_contDiff hψ d).continuous
  have hPc : HasCompactSupport P := rareUnitBump.hasCompactSupport.fderiv_apply (𝕜 := ℝ) d
  obtain ⟨C,hC⟩ := hPc.exists_bound_of_continuousOn hP.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun n x => ?_⟩
  have hp (y : Coordinates 4) : ‖P y‖ ≤ max C 0 := by
    by_cases hy : y ∈ tsupport P
    · exact (hC y hy).trans (le_max_left _ _)
    · have h₀ : P y = 0 := by
        by_contra hn
        exact hy (subset_tsupport _ hn)
      rw [h₀,norm_zero]
      exact le_max_right _ _
  have hs := ((hψ.differentiable (by simp) (rareCutoffScale n • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul (rareCutoffScale n))).fderiv
  have hEq : rareDirectionalDerivative d (rareExpandingCutoff n) x =
      rareCutoffScale n*P (rareCutoffScale n • x) := by
    change fderiv ℝ (ψ ∘ fun y => rareCutoffScale n • y) x d = _
    rw [hs,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.map_smul,smul_eq_mul]
    rfl
  rw [hEq,norm_mul,Real.norm_of_nonneg (rareCutoffScale_pos n).le,mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left (hp _) (rareCutoffScale_pos n).le

theorem rareExpandingCutoff_directionalSecond_bound (d : Coordinates 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖rareDirectionalDerivative d
      (rareDirectionalDerivative d (rareExpandingCutoff n)) x‖ ≤ C*(rareCutoffScale n)^2 := by
  let ψ : Coordinates 4 → ℝ := rareUnitBump
  let P := rareDirectionalDerivative d ψ
  let Q := rareDirectionalDerivative d P
  have hψ : ContDiff ℝ ∞ ψ := rareUnitBump.contDiff
  have hP : ContDiff ℝ ∞ P := rareDirectionalDerivative_contDiff hψ d
  have hQ : Continuous Q := (rareDirectionalDerivative_contDiff hP d).continuous
  have hQc : HasCompactSupport Q := (rareUnitBump.hasCompactSupport.fderiv_apply (𝕜 := ℝ) d).fderiv_apply (𝕜 := ℝ) d
  obtain ⟨C,hC⟩ := hQc.exists_bound_of_continuousOn hQ.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun n x => ?_⟩
  have hSign (y : Coordinates 4) : ‖Q y‖ ≤ max C 0 := by
    by_cases hy : y ∈ tsupport Q
    · exact (hC y hy).trans (le_max_left _ _)
    · have h₀ : Q y = 0 := by
        by_contra hn
        exact hy (subset_tsupport _ hn)
      rw [h₀,norm_zero]
      exact le_max_right _ _
  let c := rareCutoffScale n
  have hL (y : Coordinates 4) := (hasFDerivAt_id (𝕜 := ℝ) y).const_smul c
  have hEq : rareDirectionalDerivative d (rareExpandingCutoff n) = fun y => c*P (c • y) := by
    funext y
    have hs := ((hψ.differentiable (by simp) (c • y)).hasFDerivAt.comp y (hL y)).fderiv
    change fderiv ℝ (ψ ∘ fun z => c • z) y d = _
    rw [hs,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.map_smul,smul_eq_mul]
    rfl
  have h2 := (((hP.differentiable (by simp) (c • x)).hasFDerivAt.comp x (hL x)).const_mul c).fderiv
  change fderiv ℝ (fun y => c*P (c • y)) x = _ at h2
  rw [hEq,rareDirectionalDerivative]
  change ‖fderiv ℝ (fun y => c*P (c • y)) x d‖ ≤ _
  rw [h2,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.map_smul,smul_eq_mul,smul_eq_mul]
  change ‖c*(c*Q (c • x))‖ ≤ max C 0*c^2
  rw [← mul_assoc,← pow_two,norm_mul,Real.norm_of_nonneg (sq_nonneg c),mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left (hSign _) (sq_nonneg c)

theorem tendsto_integral_mul_expandingCutoff
    (F : Coordinates 4 → ℝ) (hF : Integrable F) :
    Tendsto (fun n => ∫ x,F x*rareExpandingCutoff n x) atTop (𝓝 (∫ x,F x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖)
    (.of_forall fun n => hF.aestronglyMeasurable.mul
      (rareExpandingCutoff_contDiff n).continuous.aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun x => ?_) hF.norm ?_
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (rareExpandingCutoff_abs_le n x) (norm_nonneg _)).trans_eq (mul_one _)
  · refine .of_forall fun x => ?_
    simpa only [mul_one] using (rareExpandingCutoff_tendsto x).const_mul (F x)

theorem integral_directionalDerivative_mul_global_eq
    {g f : Coordinates 4 → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (d : Coordinates 4)
    (hg₂ : MemLp g 2 volume) (hf₂ : MemLp f 2 volume)
    (hDg₂ : MemLp (rareDirectionalDerivative d g) 2 volume)
    (hDf₂ : MemLp (rareDirectionalDerivative d f) 2 volume) :
    (∫ x,g x*rareDirectionalDerivative d f x) = -(∫ x,rareDirectionalDerivative d g x*f x) := by
  let G (x : Coordinates 4) := g x*rareDirectionalDerivative d f x
  let F (x : Coordinates 4) := rareDirectionalDerivative d g x*f x
  let B (x : Coordinates 4) := g x*f x
  have hG : Integrable G := hg₂.integrable_mul hDf₂
  have hF : Integrable F := hDg₂.integrable_mul hf₂
  have hB : Integrable B := hg₂.integrable_mul hf₂
  obtain ⟨C,hC,hD⟩ := rareExpandingCutoff_directional_bound d
  have hE (n : ℕ) : Integrable (fun x => B x*rareDirectionalDerivative d (rareExpandingCutoff n) x) := by
    refine (hB.norm.const_mul (C*rareCutoffScale n)).mono'
      (hB.aestronglyMeasurable.mul (rareDirectionalDerivative_contDiff
        (rareExpandingCutoff_contDiff n) d).continuous.aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [norm_mul,mul_comm (C*rareCutoffScale n)]
    exact mul_le_mul_of_nonneg_left (hD n x) (norm_nonneg _)
  have hErr : Tendsto (fun n => ∫ x,B x*rareDirectionalDerivative d (rareExpandingCutoff n) x)
      atTop (𝓝 0) := by
    have hDom := ((rareCutoffScale_tendsto.const_mul C).mul_const (∫ x,‖B x‖))
    simp only [mul_zero,zero_mul] at hDom
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun n => ?_) hDom
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae (hE n).norm (hB.norm.const_mul _) (.of_forall fun x => ?_)
    change ‖B x*rareDirectionalDerivative d (rareExpandingCutoff n) x‖ ≤ (C*rareCutoffScale n)*‖B x‖
    rw [norm_mul,mul_comm (C*rareCutoffScale n)]
    exact mul_le_mul_of_nonneg_left (hD n x) (norm_nonneg _)
  have hEq (n : ℕ) : (∫ x,G x*rareExpandingCutoff n x)+(∫ x,B x*rareDirectionalDerivative d
      (rareExpandingCutoff n) x) = -(∫ x,F x*rareExpandingCutoff n x) := by
    let χ := rareExpandingCutoff n
    have hχ := rareExpandingCutoff_contDiff n
    have hSupp : HasCompactSupport (fun x => f x*χ x) := by
      simpa only [mul_comm] using (rareExpandingCutoff_compact n).mul_right (f' := f)
    have h := integral_directionalDerivative_mul_test_eq hg (hf.mul hχ) hSupp d
    have hProd (x : Coordinates 4) : g x*rareDirectionalDerivative d (fun y => f y*χ y) x =
        G x*χ x+B x*rareDirectionalDerivative d χ x := by
      have h' := (((hf.differentiable (by simp)) x).hasFDerivAt.mul
        ((hχ.differentiable (by simp)) x).hasFDerivAt).fderiv
      change g x*fderiv ℝ (fun y => f y*χ y) x d = _
      rw [h']
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
        G,B,rareDirectionalDerivative]
      ring
    have hL : Integrable (fun x => G x*χ x) := hG.norm.mono'
      (hG.aestronglyMeasurable.mul hχ.continuous.aestronglyMeasurable) (.of_forall fun x => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (rareExpandingCutoff_abs_le n x) (norm_nonneg _)).trans_eq (mul_one _))
    change (∫ x,g x*rareDirectionalDerivative d (fun y => f y*χ y) x) =
      -(∫ x,rareDirectionalDerivative d g x*(f x*χ x)) at h
    simp_rw [hProd] at h
    rw [integral_add hL (hE n)] at h
    simpa only [F,mul_assoc] using h
  have hL := (tendsto_integral_mul_expandingCutoff G hG).add hErr
  rw [add_zero] at hL
  exact tendsto_nhds_unique hL
    ((tendsto_integral_mul_expandingCutoff F hF).neg.congr' (.of_forall fun n => (hEq n).symm))

end FixedMass
