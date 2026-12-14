import PAM4D.AngledHeatPath
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Time regularity of the physical angled heat path

The lattice sum is continuous at each positive time by a common
summable majorant on that time's neighborhood.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Interval Topology

noncomputable section

namespace PAM4D

theorem euclideanHeat4_interval_time_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hba : b ≤ 4 * a) (x : Coordinates 4) :
    euclideanHeat4 a x ≤ 16 * euclideanHeat4 b x := by
  have hb := ha.trans_le hab
  have hFactor : ((4 * Real.pi * a) ^ 2)⁻¹ =
      (b / a) ^ 2 * ((4 * Real.pi * b) ^ 2)⁻¹ := by
    field_simp [Real.pi_ne_zero, ha.ne', hb.ne']
    ring
  have hFour : (b / a) ^ 2 ≤ 16 := by
    have h := pow_le_pow_left₀ (div_nonneg hb.le ha.le) ((div_le_iff₀ ha).mpr hba) 2
    norm_num at h
    exact h
  have hExponent : Real.exp (-squareSum x / (4 * a)) ≤ Real.exp (-squareSum x / (4 * b)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (squareSum_nonneg x) (by positivity)
      (mul_le_mul_of_nonneg_left hab (by norm_num)))
  simp only [euclideanHeat4, hFactor]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul hFour (mul_le_mul_of_nonneg_left hExponent (by positivity)) (by positivity)
    (by positivity)

private theorem angledEuclideanHeat4_continuousAt {u : ℂ} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 < s)
    (x : Coordinates 4) : ContinuousAt (fun v : ℝ ↦ complexHeat4 (u * (v : ℂ)) x) s := by
  have hu₀ : u ≠ 0 := by intro h; simp [h] at hu
  have hs₀ : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hNonzero : u * (s : ℂ) ≠ 0 := mul_ne_zero hu₀ hs₀
  have hC : (((4 * Real.pi : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (show (4 : ℝ) ≠ 0 by norm_num) Real.pi_ne_zero)
  have hz : ContinuousAt (fun v : ℝ ↦ u * (v : ℂ)) s :=
    (continuous_const.mul Complex.continuous_ofReal).continuousAt
  have hp : ContinuousAt (fun v : ℝ ↦ ((((4 * Real.pi : ℝ) : ℂ) * (u * (v : ℂ)))⁻¹) ^ 2) s :=
    ((continuousAt_const.mul hz).inv₀ (mul_ne_zero hC hNonzero)).pow _
  have hq : ContinuousAt (fun v : ℝ ↦ Complex.exp
      (((-(squareSum x / 4) : ℝ) : ℂ) * (u * (v : ℂ))⁻¹)) s :=
    (continuousAt_const.mul (hz.inv₀ hNonzero)).cexp
  exact hp.mul hq

private theorem angledEuclideanHeat4_local_bound {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    {s v : ℝ} (hs : 0 < s) (hv : s / 2 < v ∧ v < 2 * s) (x : Coordinates 4) :
    ‖complexHeat4 (u * (v : ℂ)) x‖ ≤
      (16 * u.re⁻¹ ^ 2) * euclideanHeat4 (2 * s / u.re) x := by
  have hv₀ : 0 < v := by linarith [hv.1]
  have hNorm : ‖u * (v : ℂ)‖ = v := by
    rw [norm_mul, hu, Complex.norm_real, Real.norm_of_nonneg hv₀.le, one_mul]
  have hu₀ : u * (v : ℂ) ≠ 0 := by exact norm_pos_iff.mp (hNorm.symm ▸ hv₀)
  have hSector : u.re * ‖u * (v : ℂ)‖ ≤ (u * (v : ℂ)).re := by
    rw [hNorm, Complex.mul_re]
    simp
  have h := complexHeat4_sector_bound huRe hu₀ hSector x
  rw [hNorm] at h
  have hRange' : v / u.re ≤ 2 * s / u.re ∧ 2 * s / u.re ≤ 4 * (v / u.re) := by
    constructor
    · exact div_le_div_of_nonneg_right hv.2.le huRe.le
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [hv.1]) huRe.le
  refine h.trans ((mul_le_mul_of_nonneg_left
    (euclideanHeat4_interval_time_bound (div_pos hv₀ huRe) hRange'.1 hRange'.2 _) (by positivity)).trans_eq ?_)
  ring

theorem euclideanHeat4_summable_lattice {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (z : Coordinates 4) :
    Summable (fun k : Grid 4 ↦ euclideanHeat4 b (z + gridPoint L k)) ∧
      (∑' k : Grid 4, euclideanHeat4 b (z + gridPoint L k)) = periodHeat4Real L b z := by
  have hFin : (∑' k : Grid 4, ENNReal.ofReal (euclideanHeat4 b (z + gridPoint L k))) ≠ ⊤ :=
    (periodHeat4_finite hL hb z).ne
  have h := ENNReal.summable_toReal hFin
  refine ⟨by simpa only [ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)] using h, ?_⟩
  change _ = (∑' k : Grid 4, ENNReal.ofReal (euclideanHeat4 b (z + gridPoint L k))).toReal
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)]

/-- The actual series defining the angled heat kernel is continuous in
positive heat time, including on the compact torus. -/
theorem angledTorusHeat4_time_continuousAt (L : ℝ) [hL : Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) {s : ℝ} (hs : 0 < s) (x : PAMTorus L) :
    ContinuousAt (fun v ↦ angledTorusHeat4 L u v x) s := by
  let z := torusRepresentative4 L x
  let b := 2 * s / u.re
  let C := 16 * u.re⁻¹ ^ 2
  let f (v : ℝ) (k : Grid 4) := complexHeat4 (u * (v : ℂ)) (z + gridPoint L k)
  have hb : 0 < b := by dsimp [b]; positivity
  have hSum := (euclideanHeat4_summable_lattice hL.out hb z).1.mul_left C
  have hRange : ∀ᶠ v in 𝓝 s, s / 2 < v ∧ v < 2 * s :=
    isOpen_Ioo.mem_nhds (show s ∈ Ioo (s / 2) (2 * s) from ⟨by linarith, by linarith⟩)
  have hBd : ∀ᶠ v in 𝓝 s, ∀ k, ‖f v k‖ ≤ C * euclideanHeat4 b (z + gridPoint L k) := by
    filter_upwards [hRange] with v hv k
    exact angledEuclideanHeat4_local_bound hu huRe hs hv _
  have h := tendsto_tsum_of_dominated_convergence hSum
    (fun k ↦ (angledEuclideanHeat4_continuousAt hu hs (z + gridPoint L k)).tendsto) hBd
  have hsEq : (∑' k, f s k) = angledTorusHeat4 L u s x := by
    simp only [f, z, angledTorusHeat4, if_pos hs, compactTorusComplexHeat4, periodComplexHeat4]
  change Tendsto (fun v ↦ angledTorusHeat4 L u v x) (𝓝 s) (𝓝 (angledTorusHeat4 L u s x))
  rw [← hsEq]
  refine h.congr' ?_
  filter_upwards [hRange] with v hv
  have hv₀ : 0 < v := by linarith [hv.1]
  simp only [f, z, angledTorusHeat4, if_pos hv₀, compactTorusComplexHeat4, periodComplexHeat4]

private theorem angledTorusHeat4_local_norm_bound (L : ℝ) [hL : Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) {s v : ℝ} (hs : 0 < s)
    (hv : s / 2 < v ∧ v < 2 * s) (x : PAMTorus L) :
    ‖angledTorusHeat4 L u v x‖ ≤
      (16 * u.re⁻¹ ^ 2) * compactTorusHeat4 L (2 * s / u.re) x := by
  let z := torusRepresentative4 L x
  let b := 2 * s / u.re
  let C := 16 * u.re⁻¹ ^ 2
  let F (k : Grid 4) := complexHeat4 (u * (v : ℂ)) (z + gridPoint L k)
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨hS, he⟩ := euclideanHeat4_summable_lattice hL.out hb z
  have hDom (k : Grid 4) : ‖F k‖ ≤ C * euclideanHeat4 b (z + gridPoint L k) :=
    angledEuclideanHeat4_local_bound hu huRe hs hv _
  have hF : Summable (fun k : Grid 4 ↦ ‖F k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hDom (hS.mul_left C)
  have hv₀ : 0 < v := by linarith [hv.1]
  rw [angledTorusHeat4, if_pos hv₀]
  change ‖∑' k, F k‖ ≤ C * periodHeat4Real L b z
  calc
    _ ≤ ∑' k, ‖F k‖ := norm_tsum_le_tsum_norm hF
    _ ≤ ∑' k : Grid 4, C * euclideanHeat4 b (z + gridPoint L k) :=
      Summable.tsum_le_tsum hDom hF (hS.mul_left C)
    _ = _ := by rw [tsum_mul_left, he]

private theorem angledHeatPathIntegrand4_local_bound (L : ℝ) [hL : Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {s : ℝ} (hs : 0 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v, s / 2 < v → v < 2 * s →
      ∀ x, ‖angledHeatPathIntegrand4 L u m v x‖ ≤ B := by
  let b := 2 * s / u.re
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨K, hK, hKBound⟩ := periodHeat4Real_uniform
  refine ⟨Real.exp (‖m * u‖ * (2 * s)) * ((16 * u.re⁻¹ ^ 2) * (K * (b⁻¹ ^ 2 + L⁻¹ ^ 4))),
    by positivity, ?_⟩
  intro v hv₁ hv₂ x
  have hv : 0 < v := by linarith
  have he : ‖Complex.exp (-(m * u) * (v : ℂ))‖ ≤ Real.exp (‖m * u‖ * (2 * s)) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
    have hh := (neg_le_abs (m * u).re).trans (Complex.abs_re_le_norm (m * u))
    exact mul_le_mul hh hv₂.le hv.le (norm_nonneg _)
  have hT := angledTorusHeat4_local_norm_bound L hu huRe hs ⟨hv₁,hv₂⟩ x
  have hQ : compactTorusHeat4 L b x ≤ K * (b⁻¹ ^ 2 + L⁻¹ ^ 4) := hKBound hL.out hb _
  rw [angledHeatPathIntegrand4, norm_mul, norm_mul, hu, one_mul]
  exact mul_le_mul he (hT.trans (mul_le_mul_of_nonneg_left hQ (by positivity)))
    (norm_nonneg _) (Real.exp_pos _).le

private theorem angledHeatPathIntegrand4_time_continuousAt (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {s : ℝ} (hs : 0 < s) (x : PAMTorus L) :
    ContinuousAt (fun v ↦ angledHeatPathIntegrand4 L u m v x) s := by
  have hExp : Continuous (fun v : ℝ ↦ u * Complex.exp (-(m * u) * (v : ℂ))) :=
    continuous_const.mul (continuous_const.mul Complex.continuous_ofReal).cexp
  exact hExp.continuousAt.mul (angledTorusHeat4_time_continuousAt L hu huRe hs x)

theorem angledHeatPathIntegrand4_integrable (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (s : ℝ) :
    Integrable (angledHeatPathIntegrand4 L u m s) := by
  by_cases hs : 0 < s
  · obtain ⟨B, _, hB⟩ := angledHeatPathIntegrand4_local_bound L hu huRe m hs
    refine (integrable_const B).mono'
      ((angledHeatPathIntegrand4_joint_measurable L hu huRe m).comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun x ↦ hB s (by linarith) (by linarith) x)
  · have hz : angledHeatPathIntegrand4 L u m s = fun _ ↦ 0 := by
      funext x
      simp [angledHeatPathIntegrand4, angledTorusHeat4, hs]
    rw [hz]
    exact integrable_zero _ _ _

private theorem integrated_norm_sub_tendsto_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {F : ℝ → X → ℂ} {s : ℝ} {B : ℝ}
    (hM : ∀ v, Measurable (F v)) (hC : ∀ x, ContinuousAt (fun v ↦ F v x) s)
    (hNear : ∀ᶠ v in 𝓝 s, ∀ x, ‖F v x‖ ≤ B) :
    Tendsto (fun v : ℝ ↦ ∫ x, ‖F v x - F s x‖ ∂μ) (𝓝 s) (𝓝 (0 : ℝ)) := by
  let D (v : ℝ) (x : X) : ℝ := ‖F v x - F s x‖
  have hs := hNear.self_of_nhds
  have hBound : ∀ᶠ v in 𝓝 s, ∀ᵐ x ∂μ, ‖D v x‖ ≤ 2 * B := by
    filter_upwards [hNear] with v hv
    refine .of_forall fun x ↦ ?_
    change ‖(‖F v x - F s x‖ : ℝ)‖ ≤ 2 * B
    rw [Real.norm_of_nonneg (norm_nonneg (F v x - F s x)), two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hv x) (hs x))
  have hLim (x : X) : Tendsto (fun v ↦ D v x) (𝓝 s) (𝓝 ((0 : X → ℝ) x)) := by
    have hc : ContinuousAt (fun v ↦ F v x - F s x) s := (hC x).sub continuousAt_const
    have hd : Tendsto (fun v ↦ D v x) (𝓝 s) (𝓝 (D s x)) := hc.norm.tendsto
    simpa only [D, sub_self, norm_zero, Pi.zero_apply] using hd
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 s) (F := D) (f := 0)
    (fun _ ↦ 2 * B) (.of_forall fun v ↦ ((hM v).sub (hM s)).norm.aestronglyMeasurable) hBound
    (integrable_const _) (.of_forall hLim)
  simpa only [Pi.zero_apply, integral_zero] using h

/-- Positive-time continuity of the actual connector in the spatial
Haar `L¹` norm. -/
theorem angledHeatPathIntegrand4_norm_sub_tendsto_zero (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun v : ℝ ↦ ∫ x : PAMTorus L,
      ‖angledHeatPathIntegrand4 L u m v x - angledHeatPathIntegrand4 L u m s x‖) (𝓝 s) (𝓝 (0 : ℝ)) := by
  obtain ⟨B, _, hB⟩ := angledHeatPathIntegrand4_local_bound L hu huRe m hs
  apply integrated_norm_sub_tendsto_zero (B := B)
    (fun v ↦ (angledHeatPathIntegrand4_joint_measurable L hu huRe m).comp measurable_prodMk_left)
    (angledHeatPathIntegrand4_time_continuousAt L hu huRe m hs)
  have hRange : ∀ᶠ v in 𝓝 s, s / 2 < v ∧ v < 2 * s :=
    isOpen_Ioo.mem_nhds (show s ∈ Ioo (s / 2) (2 * s) from ⟨by linarith, by linarith⟩)
  exact hRange.mono fun v hv ↦ hB v hv.1 hv.2

/-- Continuity of the time-dependent connector under any bounded
measurable spatial test. -/
theorem angledHeatPath_test_integrand_continuousAt (L : ℝ) [hL : Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {s : ℝ} (hs : 0 < s)
    (ψ : PAMTorus L → ℂ) (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) :
    ContinuousAt (fun v ↦ ∫ x, angledHeatPathIntegrand4 L u m v x * ψ x) s := by
  let F (v : ℝ) (x : PAMTorus L) := angledHeatPathIntegrand4 L u m v x * ψ x
  obtain ⟨D, hD, hBound⟩ := angledHeatPathIntegrand4_local_bound L hu huRe m hs
  have hM : Measurable (Function.uncurry F) :=
    (angledHeatPathIntegrand4_joint_measurable L hu huRe m).mul (hψ.comp measurable_snd)
  have hAt (x : PAMTorus L) : ContinuousAt (fun v ↦ F v x) s := by
    exact (angledHeatPathIntegrand4_time_continuousAt L hu huRe m hs x).mul continuousAt_const
  change Tendsto _ _ _
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ D * B)
    (.of_forall fun v ↦ (hM.comp measurable_prodMk_left).aestronglyMeasurable) ?_
    (integrable_const _) (.of_forall fun x ↦ (hAt x).tendsto)
  have hRange : ∀ᶠ v in 𝓝 s, s / 2 < v ∧ v < 2 * s :=
    isOpen_Ioo.mem_nhds (show s ∈ Ioo (s / 2) (2 * s) from ⟨by linarith, by linarith⟩)
  filter_upwards [hRange] with v hv
  refine .of_forall fun x ↦ ?_
  simpa only [F, norm_mul] using mul_le_mul (hBound v hv.1 hv.2 x) (hB x) (norm_nonneg _) hD

/-- Differentiating a tested heat path at positive time selects its
actual connector. This follows from the tested Haar Fubini identity and
local time regularity of the periodized Gaussian. -/
theorem angledHeatPath_test_hasDerivAt (L : ℝ) [Fact (0 < L)] {u : ℂ}
    (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) {s : ℝ} (hs : 0 < s)
    (ψ : PAMTorus L → ℂ) (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) :
    HasDerivAt (fun v ↦ ∫ x, angledHeatPath4 L u m v x * ψ x)
      (∫ x, angledHeatPathIntegrand4 L u m s x * ψ x) s := by
  let F (v : ℝ) := ∫ x, angledHeatPathIntegrand4 L u m v x * ψ x
  have hMeas : Measurable F := by
    have h := (angledHeatPathIntegrand4_joint_measurable L hu huRe m).mul (hψ.comp measurable_snd)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hIntegrable : IntervalIntegrable F volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
    have hi := angledIntegrand_integrable_Ioc L hu huRe m s
    have hm : Integrable (fun p : ℝ × PAMTorus L ↦ angledHeatPathIntegrand4 L u m p.1 p.2 * ψ p.2)
        ((volume.restrict (Ioc 0 s)).prod volume) := by
      apply (hi.norm.mul_const B).mono'
        ((angledHeatPathIntegrand4_joint_measurable L hu huRe m).mul
          (hψ.comp measurable_snd)).aestronglyMeasurable
      exact .of_forall fun p ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    exact hm.integral_prod_left
  have hd := intervalIntegral.integral_hasDerivAt_right hIntegrable
    hMeas.stronglyMeasurable.stronglyMeasurableAtFilter
    (angledHeatPath_test_integrand_continuousAt L hu huRe m hs ψ hψ hB)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with v hv
  rw [intervalIntegral.integral_of_le hv.le]
  exact angledHeatPath4_tested_fubini L hu huRe m v ψ hψ B hB

end PAM4D
