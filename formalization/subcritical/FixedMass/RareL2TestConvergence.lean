import FixedMass.RareWeakGradientClosure
import FixedMass.RareMarkedCellTail

/-! Strong L² approximation against a fixed L² test, also after
applying a scalar contraction preserving zero. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000
set_option maxRecDepth 3000

theorem integral_abs_rareL2_mul_le (u v : EuclideanRealL2) :
    (∫ x,|u x*v x|) ≤ ‖u‖*‖v‖ := by
  have h := rare_cell_integral_abs_mul_le (univ : Set (Coordinates 4)) u v
  rwa [setIntegral_univ,setIntegral_univ,setIntegral_univ,rareL2_integral_sq,rareL2_integral_sq,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h

theorem tendsto_integral_fixedTest_mul_L2 (u : ℕ → EuclideanRealL2) (u₀ : EuclideanRealL2)
    (hU : Tendsto u atTop (𝓝 u₀)) (f : Coordinates 4 → ℝ) (hf : MemLp f 2 volume) :
    Tendsto (fun n => ∫ x,u n x*f x) atTop (𝓝 (∫ x,u₀ x*f x)) := by
  simp_rw [rareL2_test_pairing _ hf]
  exact tendsto_const_nhds.inner hU

theorem tendsto_L1Norm_mul_fixedTest_L2 (u : ℕ → EuclideanRealL2) (u₀ : EuclideanRealL2)
    (hU : Tendsto u atTop (𝓝 u₀)) (f : Coordinates 4 → ℝ) (hf : MemLp f 2 volume) :
    Tendsto (fun n => ∫ x,‖(u n x-u₀ x)*f x‖) atTop (𝓝 0) := by
  let F : EuclideanRealL2 := hf.toLp f
  have hU' := (tendsto_iff_norm_sub_tendsto_zero.mp hU).mul_const ‖F‖
  rw [zero_mul] at hU'
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hU'
  refine .of_forall fun n => ?_
  refine (le_of_eq ?_).trans (integral_abs_rareL2_mul_le (u n-u₀) F)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (u n) u₀,hf.coeFn_toLp] with x hx hF
  change ‖(u n x-u₀ x)*f x‖ = |(u n-u₀) x*F x|
  rw [hx,Pi.sub_apply,hF,Real.norm_eq_abs]

private theorem memLp_rareRealL2Map {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (hZero : g 0 = 0)
    (u : EuclideanRealL2) : MemLp (fun x => g (u x)) 2 (volume : Measure (Coordinates 4)) := by
  refine (Lp.memLp u).norm.mono' (hg.continuous.comp_aestronglyMeasurable
    (Lp.memLp u).aestronglyMeasurable) (.of_forall fun x => ?_)
  have h := hg.dist_le_mul (u x) 0
  simpa only [hZero,dist_zero_right,NNReal.coe_one,one_mul] using h

def rareRealL2Map {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (hZero : g 0 = 0)
    (u : EuclideanRealL2) : EuclideanRealL2 :=
  (memLp_rareRealL2Map hg hZero u).toLp (fun x => g (u x))

theorem rareRealL2Map_coe {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (hZero : g 0 = 0) (u : EuclideanRealL2) :
    ⇑(rareRealL2Map hg hZero u) =ᵐ[(volume : Measure (Coordinates 4))] fun x => g (u x) :=
  (memLp_rareRealL2Map hg hZero u).coeFn_toLp

theorem continuous_rareRealL2Map {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (hZero : g 0 = 0) :
    Continuous (rareRealL2Map hg hZero) := by
  suffices h : LipschitzWith 1 (rareRealL2Map hg hZero) by exact h.continuous
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [dist_eq_norm,NNReal.coe_one,one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [rareRealL2Map_coe hg hZero u,rareRealL2Map_coe hg hZero v,Lp.coeFn_sub u v,
    Lp.coeFn_sub (rareRealL2Map hg hZero u) (rareRealL2Map hg hZero v)] with x hu hv hUV hDiff
  rw [hUV,hDiff,Pi.sub_apply,Pi.sub_apply,hu,hv]
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using hg.dist_le_mul (u x) (v x)

theorem tendsto_integral_fixedTest_mul_L2_nonlinear
    (u : ℕ → EuclideanRealL2) (u₀ : EuclideanRealL2) (hU : Tendsto u atTop (𝓝 u₀))
    (f : Coordinates 4 → ℝ) (hf : MemLp f 2 volume)
    {g : ℝ → ℝ} (hg : LipschitzWith 1 g) (hZero : g 0 = 0) :
    Tendsto (fun n => ∫ x,g (u n x)*f x) atTop (𝓝 (∫ x,g (u₀ x)*f x)) := by
  have h := tendsto_integral_fixedTest_mul_L2 _ _ ((continuous_rareRealL2Map hg hZero).continuousAt.tendsto.comp hU)
    f hf
  have hEq (v : EuclideanRealL2) : (∫ x,rareRealL2Map hg hZero v x*f x) = ∫ x,g (v x)*f x := by
    apply integral_congr_ae
    filter_upwards [rareRealL2Map_coe hg hZero v] with x hx
    rw [hx]
  simp only [Function.comp_def,hEq] at h
  exact h

end FixedMass
