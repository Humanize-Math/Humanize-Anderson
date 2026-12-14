import FixedMass.RarePeriodicLaplacian
import FixedMass.RareSpatialDilation
import FixedMass.ScreeningCutoffLipschitz

/-! Smooth compact cutoffs in the large chart with uniform physical size
and their exact transport to the unit torus. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace NNReal Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

def rareTorusExpansion (L : ℝ) [Fact (0 < L)] (x : UnitTorus) : PAMTorus L :=
  fun i => (AddCircle.homeomorphAddCircle L 1 (Fact.out : 0 < L).ne' one_ne_zero).symm (x i)

theorem continuous_rareTorusExpansion (L : ℝ) [Fact (0 < L)] :
    Continuous (rareTorusExpansion L) :=
  continuous_pi fun i =>
    (AddCircle.homeomorphAddCircle L 1 (Fact.out : 0 < L).ne' one_ne_zero).symm.continuous.comp
      (continuous_apply i)

theorem rareTorusExpansion_dilation (L : ℝ) [Fact (0 < L)] (x : PAMTorus L) :
    rareTorusExpansion L (rareTorusDilation L x) = x := by
  funext i
  exact Homeomorph.symm_apply_apply _ _

theorem rareTorusDilation_expansion (L : ℝ) [Fact (0 < L)] (x : UnitTorus) :
    rareTorusDilation L (rareTorusExpansion L x) = x := by
  funext i
  exact Homeomorph.apply_symm_apply _ _

theorem rareTorusExpansion_projection (L : ℝ) [Fact (0 < L)] (x : Coordinates 4) :
    rareTorusExpansion L (torusProjection4 1 x) = torusProjection4 L (L • x) := by
  have hL : 0 < L := Fact.out
  have h := rareTorusDilation_projection L (L • x)
  rw [smul_smul,inv_mul_cancel₀ hL.ne',one_smul] at h
  rw [← h,rareTorusExpansion_dilation]

def rareUnitTorusCutoff (L : ℝ) [Fact (0 < L)] (χ : C(PAMTorus L,ℂ)) : C(UnitTorus,ℂ) :=
  χ.comp ⟨rareTorusExpansion L,continuous_rareTorusExpansion L⟩

theorem rareUnitTorusCutoff_dilation (L : ℝ) [Fact (0 < L)] (χ : C(PAMTorus L,ℂ))
    (x : PAMTorus L) : rareUnitTorusCutoff L χ (rareTorusDilation L x) = χ x := by
  change χ (rareTorusExpansion L (rareTorusDilation L x)) = χ x
  rw [rareTorusExpansion_dilation]

theorem rareUnitTorusCutoff_rescale (L : ℝ) [Fact (0 < L)] (χ : C(PAMTorus L,ℂ))
    (u : UnitTorusL2) :
    rareTorusRescaling L (torusMultiplication (rareUnitTorusCutoff L χ) u) =
      torusMultiplication χ (rareTorusRescaling L u) := by
  have h := rareTransportOperator_coe_of_multiplication L (torusMultiplication (rareUnitTorusCutoff L χ))
    (rareUnitTorusCutoff L χ) u (torusMultiplication_coe _ _)
  rw [rareTransportOperator_apply] at h
  apply Lp.ext
  refine h.trans (EventuallyEq.trans (.of_forall fun x => ?_)
    (torusMultiplication_coe χ (rareTorusRescaling L u)).symm)
  exact congrArg (· * rareTorusRescaling L u x) (rareUnitTorusCutoff_dilation L χ x)

private theorem rareCenteredLift_fderiv_le {f : Coordinates 4 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hFc : HasCompactSupport f)
    {K : ℝ≥0} (hK : ∀ x, ‖fderiv ℝ f x‖ ≤ (K : ℝ)) (L : ℝ) [Fact (0 < L)]
    (hSupp : tsupport f ⊆ rareCenteredOpenCell L) (x : Coordinates 4) :
    ‖fderiv ℝ (fun z => f (rareCenteredRepresentative L (torusProjection4 L z))) x‖ ≤ (K : ℝ) := by
  by_cases hx : torusProjection4 L x ∈ torusProjection4 L '' tsupport f
  · obtain ⟨y,hy,hxy⟩ := hx
    obtain ⟨l,_,hl⟩ := rareCenteredLift_eq_near_support L hSupp hy hxy.symm
    have hD := ((hf.differentiable (by simp) (x-l)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const l)).fderiv
    change fderiv ℝ (fun z => f (z-l)) x = _ at hD
    rw [hl.fderiv_eq,hD,ContinuousLinearMap.comp_id]
    exact hK (x-l)
  · rw [(rareCenteredLift_eq_zero_off_support L hFc hx).fderiv_eq,fderiv_const]
    simpa only [Pi.zero_apply,norm_zero] using K.coe_nonneg

theorem rareUnitTorusCutoff_lipschitz {f : Coordinates 4 → ℂ} (hf : ContDiff ℝ ∞ f)
    (hFc : HasCompactSupport f) {K : ℝ≥0} (hK : ∀ x, ‖fderiv ℝ f x‖ ≤ (K : ℝ))
    (L : ℝ) [Fact (0 < L)] (hSupp : tsupport f ⊆ rareCenteredOpenCell L) :
    LipschitzWith (K*Real.toNNReal L)
      (rareUnitTorusCutoff L (rareCenteredSmoothPeriodization L hf hFc hSupp)) := by
  have hL : 0 < L := Fact.out
  let F := rareCenteredSmoothPeriodization L hf hFc hSupp
  let fL (z : Coordinates 4) := F (torusProjection4 L z)
  have hSmooth : ContDiff ℝ ∞ fL := rareCenteredSmoothPeriodization_contDiff L hf hFc hSupp
  have hNorm (x : Coordinates 4) : ‖fderiv ℝ fL x‖ ≤ (K : ℝ) :=
    rareCenteredLift_fderiv_le hf hFc hK L hSupp x
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨a,b,ha,hb,hDist⟩ := exists_balanced_unitTorus_lift y x
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fL) (C := (K : ℝ))
    (fun z _ => hSmooth.differentiable (by simp) z) (fun z _ => hNorm z)
    convex_univ (Set.mem_univ (L • a)) (Set.mem_univ (L • b))
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hL.le] at h
  have hX : F (rareTorusExpansion L x) = fL (L • b) := by rw [← hb,rareTorusExpansion_projection]
  have hY : F (rareTorusExpansion L y) = fL (L • a) := by rw [← ha,rareTorusExpansion_projection]
  change dist (F (rareTorusExpansion L x)) (F (rareTorusExpansion L y)) ≤ _
  rw [dist_eq_norm,hX,hY,NNReal.coe_mul,Real.coe_toNNReal L hL.le,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDist hL.le) K.coe_nonneg)

theorem torusInitialDataL2_mul_cutoff {L : ℝ} [Fact (0 < L)]
    (χ f : C(PAMTorus L,ℂ)) :
    torusMultiplication χ (torusInitialDataL2 f) = torusInitialDataL2 (χ*f) := by
  apply Lp.ext
  filter_upwards [torusMultiplication_coe χ (torusInitialDataL2 f),
    (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure (PAMTorus L)) f),
    (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure (PAMTorus L)) (χ*f))] with x h₁ h₂ h₃
  change torusInitialDataL2 f x = f x at h₂
  change torusInitialDataL2 (χ*f) x = (χ*f) x at h₃
  rw [h₁,h₂,h₃]
  rfl

end FixedMass
