import FixedMass.RareOriginPhysicalNoise
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Euclidean tests of the microscopic field converge strongly when
the relative smoothing radius tends to a strictly positive value. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem tendsto_rareOriginNoiseTest_scale (φ : UnitTorusMollifier)
    {s : ℝ} (hs : 0 < s) (t : ℕ → ℝ) (ht₀ : ∀ n, 0 < t n)
    (ht : Tendsto t atTop (𝓝 s)) (x : Coordinates 4) :
    Tendsto (fun n => rareOriginNoiseTest φ (ht₀ n) x) atTop (𝓝 (rareOriginNoiseTest φ hs x)) := by
  let a := s/2
  let b := 2*s
  have ha : 0 < a := by dsimp [a]; positivity
  have has : a < s := by dsimp [a]; linarith
  have hsb : s < b := by dsimp [b]; linarith
  let t' n := max a (min b (t n))
  have ht'₀ (n : ℕ) : 0 < t' n := ha.trans_le (le_max_left _ _)
  have ht'b (n : ℕ) : t' n ≤ b :=
    max_le (has.le.trans hsb.le) (min_le_left _ _)
  have ht'eq : t =ᶠ[atTop] t' := (ht.eventually (Ioo_mem_nhds has hsb)).mono fun n hn => by
    change t n = max a (min b (t n))
    rw [min_eq_right hn.2.le,max_eq_right hn.1.le]
  have ht' : Tendsto t' atTop (𝓝 s) := ht.congr' ht'eq
  suffices h : Tendsto (fun n => rareOriginNoiseTest φ (ht'₀ n) x) atTop (𝓝 (rareOriginNoiseTest φ hs x)) by
    refine h.congr' (ht'eq.symm.mono fun n hn => ?_)
    exact congrArg (fun (v : Set.Ioi (0 : ℝ)) => rareOriginNoiseTest φ v.2 x)
      (Subtype.ext hn : (⟨t' n,ht'₀ n⟩ : Set.Ioi (0 : ℝ)) = ⟨t n,ht₀ n⟩)
  let F (z : ℝ) (y : Coordinates 4) := realMollifierDilation4 z φ.φ (x-y)
  let D := φ.bound/a^4
  have hB₀ : 0 ≤ φ.bound := (abs_nonneg (φ.φ 0)).trans (φ.bounded 0)
  have hD : 0 ≤ D := div_nonneg hB₀ (pow_nonneg ha.le _)
  let K := Metric.closedBall x (b*φ.radius)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hAbs (z : ℝ) (haz : a ≤ z) (y : Coordinates 4) : |F z y| ≤ D :=
    (realMollifierDilation4_abs_bound (ha.trans_le haz) φ.bounded _).trans
      (div_le_div_of_nonneg_left hB₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le haz _))
  have hZero (z : ℝ) (hz : 0 < z) (hzb : z ≤ b) (y : Coordinates 4) (hy : y ∉ K) : F z y = 0 := by
    have hFar : b*φ.radius < ‖x-y‖ := by
      apply lt_of_not_ge
      intro hn
      apply hy
      change dist y x ≤ b*φ.radius
      rwa [dist_comm,dist_eq_norm]
    exact realMollifierDilation4_support hz φ.support (x-y)
      ((mul_le_mul_of_nonneg_right hzb φ.radius_nonneg).trans_lt hFar)
  let H (n : ℕ) (y : Coordinates 4) := (F (t' n) y-F s y)^2
  have hM (n : ℕ) : AEStronglyMeasurable (H n) volume := by
    have hFn (z : ℝ) : Measurable (F z) :=
      (realMollifierDilation4_measurable z φ.smooth.continuous.measurable).comp
        (measurable_const.sub measurable_id)
    exact ((hFn (t' n)).sub (hFn s) |>.pow_const 2).aestronglyMeasurable
  have hBound (n : ℕ) : ∀ᵐ y ∂volume,
      ‖H n y‖ ≤ K.indicator (fun _ => (2*D)^2) y := .of_forall fun y => by
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      change ‖(F (t' n) y-F s y)^2‖ ≤ (2*D)^2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (by linarith only [hAbs (t' n) (le_max_left _ _) y,hAbs s has.le y])) 2
    · rw [indicator_of_not_mem hy]
      change ‖(F (t' n) y-F s y)^2‖ ≤ 0
      simp only [hZero (t' n) (ht'₀ n) (ht'b n) y hy,hZero s hs hsb.le y hy,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),norm_zero,le_refl]
  have hP (y : Coordinates 4) : Tendsto (fun n => H n y) atTop (𝓝 0) := by
    have hCont : ContinuousAt (fun z => F z y) s := by
      unfold F realMollifierDilation4
      exact ((continuousAt_id.pow 4).inv₀ (pow_ne_zero _ hs.ne')).mul
        (φ.smooth.continuous.continuousAt.comp ((continuousAt_id.inv₀ hs.ne').smul continuousAt_const))
    have h := ((hCont.tendsto.comp ht').sub_const (F s y)).pow 2
    simpa only [H,Function.comp_def,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
  have hDom : Integrable (K.indicator (fun _ => (2*D)^2)) := by
    apply (integrable_indicator_iff hK.isClosed.measurableSet).mpr
    letI : IsFiniteMeasure ((volume : Measure (Coordinates 4)).restrict K) :=
      isFiniteMeasure_restrict.mpr (hK.measure_lt_top (μ := volume)).ne
    exact integrable_const _
  have hInt := tendsto_integral_of_dominated_convergence _ hM hDom hBound (.of_forall hP)
  rw [integral_zero] at hInt
  let g := rareOriginNoiseTest φ hs x
  let g' n := rareOriginNoiseTest φ (ht'₀ n) x
  have hNorm (n : ℕ) : ‖g' n-g‖ ^ (2 : ℕ) = ∫ y,H n y := by
    rw [← rareL2_integral_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (g' n) g,rareOriginNoiseTest_coe φ (ht'₀ n) x,
      rareOriginNoiseTest_coe φ hs x] with y h₁ h₂ h₃
    change (g' n-g) y ^ (2 : ℕ) = _
    rw [h₁,Pi.sub_apply,h₂,h₃]
  have hSq : Tendsto (fun n => ‖g' n-g‖ ^ (2 : ℕ)) atTop (𝓝 0) := hInt.congr' (.of_forall fun n => (hNorm n).symm)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hR := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hR

end FixedMass
