import FixedMass.RareWeakLimitTesting
import PAM4D.HeatImages

/-! Positive-time heat testing on the expanding centered tori. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem tendsto_periodHeat4Real_of_growing_period_and_time
    {L s : ℕ → ℝ} {t : ℝ} (hL : Tendsto L atTop atTop)
    (hs : Tendsto s atTop (𝓝 t)) (ht : 0 < t) (z : Coordinates 4) :
    Tendsto (fun n => periodHeat4Real (L n) (s n) z) atTop (𝓝 (euclideanHeat4 t z)) := by
  obtain ⟨C,hC,hError⟩ := periodHeat4Real_local_image_error_scaled
  have hsI : ∀ᶠ n in atTop, t / 2 ≤ s n ∧ s n ≤ 2 * t := by
    have h := (Metric.tendsto_nhds.mp hs) (t / 2) (by positivity)
    filter_upwards [h] with n hn
    rw [Real.dist_eq,abs_lt] at hn
    exact ⟨by linarith only [hn.1],by linarith only [hn.2,ht]⟩
  have hArg : Tendsto (fun x : ℝ => -x ^ 2 / (64 * t)) atTop atBot := by
    apply tendsto_atBot.2
    intro r
    filter_upwards [eventually_ge_atTop (max 1 (-(64 * t) * r))] with x hx
    have hx₀ := (le_max_left _ _).trans hx
    have hx₁ := (le_max_right _ _).trans hx
    refine (div_le_iff₀ (by positivity : 0 < 64 * t)).2 ?_
    nlinarith only [hx₀,hx₁,mul_nonneg (show 0 ≤ x from zero_le_one.trans hx₀) (sub_nonneg.mpr hx₀)]
  have hExp : Tendsto (fun n => (C / (t / 2) ^ 2) * Real.exp (-(L n) ^ 2 / (64 * t))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (hArg.comp hL)
    simpa only [Function.comp_def,mul_zero] using h.const_mul (C / (t / 2) ^ 2)
  have hDist : Tendsto (fun n => dist (periodHeat4Real (L n) (s n) z) (euclideanHeat4 (s n) z))
      atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hExp
    have hLarge := (tendsto_atTop.1 hL) (max (2 * Real.sqrt (2 * t)) (2 * ‖z‖))
    filter_upwards [hsI,hLarge] with n hn hLn
    have hs₀ : 0 < s n := (half_pos ht).trans_le hn.1
    have hScale : 2 * Real.sqrt (s n) ≤ L n :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn.2) (by norm_num)).trans ((le_max_left _ _).trans hLn)
    have hz : ‖z‖ ≤ L n / 2 := by linarith only [(le_max_right _ _).trans hLn]
    have hE := hError hs₀ hScale z hz
    rw [Real.dist_eq]
    have hMain : |periodHeat4Real (L n) (s n) z - euclideanHeat4 (s n) z| ≤
        C * Real.exp (-(L n) ^ 2 / (32 * s n)) / (s n) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hs₀)).2 (by rw [mul_comm]; exact hE)
    have hDen : (32 * s n) ≤ 64 * t := by linarith only [hn.2]
    have hExp' : Real.exp (-(L n) ^ 2 / (32 * s n)) ≤ Real.exp (-(L n) ^ 2 / (64 * t)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div,neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hDen)
    have hSq : (t / 2) ^ 2 ≤ (s n) ^ 2 := pow_le_pow_left₀ (half_pos ht).le hn.1 2
    calc
      _ ≤ C * Real.exp (-(L n) ^ 2 / (32 * s n)) / (s n) ^ 2 := hMain
      _ ≤ C * Real.exp (-(L n) ^ 2 / (64 * t)) / (s n) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExp' hC) (sq_nonneg _)
      _ ≤ C * Real.exp (-(L n) ^ 2 / (64 * t)) / (t / 2) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hC (Real.exp_pos _).le) (sq_pos_of_pos (half_pos ht)) hSq
      _ = _ := by ring
  have hCts : ContinuousAt (fun s : ℝ => euclideanHeat4 s z) t := by
    unfold euclideanHeat4
    exact (((continuous_const.mul continuous_id).pow 2).continuousAt.inv₀ (by positivity : (4 * Real.pi * t) ^ 2 ≠ 0)).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.div
        (continuous_const.mul continuous_id).continuousAt (by positivity : 4 * t ≠ 0)))
  exact (hCts.tendsto.comp hs).congr_dist (by simpa only [Function.comp_apply,dist_comm] using hDist)

private theorem tendsto_toLp_of_uniform_bound
    {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (a : ℕ → X → ℝ) (b : X → ℝ) (ha : ∀ n, MemLp (a n) 2 ν) (hb : MemLp b 2 ν)
    {C : ℝ} (_hC : 0 ≤ C)
    (hBound : ∀ᶠ n in atTop, ∀ᵐ x ∂ν, ‖a n x - b x‖ ≤ C)
    (hPoint : ∀ᵐ x ∂ν, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (hb.toLp b)) := by
  let F (n : ℕ) (x : X) := ‖a n x - b x‖ ^ 2
  have hF (n : ℕ) : AEStronglyMeasurable (F n) ν :=
    ((((ha n).1.sub hb.1).norm.aemeasurable).pow_const 2).aestronglyMeasurable
  have hBound' : ∀ᶠ n in atTop, ∀ᵐ x ∂ν, ‖F n x‖ ≤ C ^ 2 := hBound.mono fun n hn =>
    hn.mono fun x hx => by
      dsimp only [F]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hPoint' : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 0) := hPoint.mono fun x hx => by
    have hb' : Tendsto (fun _ : ℕ => b x) atTop (𝓝 (b x)) := tendsto_const_nhds
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using ((hx.sub hb').norm.pow 2)
  have hInt := tendsto_integral_filter_of_dominated_convergence (fun _ : X => C ^ 2)
    (.of_forall hF) hBound' (integrable_const _) hPoint'
  simp only [integral_zero] at hInt
  have hDist (n : ℕ) : dist ((ha n).toLp (a n)) (hb.toLp b) = Real.sqrt (∫ x, F n x ∂ν) := by
    let w := (ha n).toLp (a n) - hb.toLp b
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg w),← real_inner_self_eq_norm_sq,
      MeasureTheory.L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    congr 1
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((ha n).toLp (a n)) (hb.toLp b),
      (ha n).coeFn_toLp, hb.coeFn_toLp] with x h₁ h₂ h₃
    change ‖w x‖ ^ 2 = F n x
    rw [h₁,Pi.sub_apply,h₂,h₃]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_zero,← hDist] using (Real.continuous_sqrt.tendsto 0).comp hInt

/-- On a compact input region the periodized Gaussian row converges in
the norm needed to test a weakly convergent Euclidean (L^2) sequence. -/
theorem tendsto_rare_localHeat_pairing
    (L s : ℕ → ℝ) (hL₀ : ∀ n, 0 < L n) (hs₀ : ∀ n, 0 < s n) {t : ℝ} (ht : 0 < t)
    (hL : Tendsto L atTop atTop) (hs : Tendsto s atTop (𝓝 t))
    (E : Set (Coordinates 4)) (hE : IsCompact E) (x : Coordinates 4)
    (u : ℕ → EuclideanRealL2) (v : EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ g : EuclideanRealL2, Tendsto (fun n => ⟪g,u n⟫_ℝ) atTop (𝓝 ⟪g,v⟫_ℝ)) :
    Tendsto (fun n => ∫ y in E, periodHeat4Real (L n) (s n) (x - y) * u n y) atTop
      (𝓝 (∫ y in E, euclideanHeat4 t (x - y) * v y)) := by
  let ν : Measure (Coordinates 4) := volume.restrict E
  letI : IsFiniteMeasure ν := ⟨by
    change (volume.restrict E) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hE.measure_lt_top⟩
  let a (n : ℕ) (y : Coordinates 4) := periodHeat4Real (L n) (s n) (x - y)
  let b (y : Coordinates 4) := euclideanHeat4 t (x - y)
  obtain ⟨M,hM,hKernel⟩ := periodHeat4Real_uniform
  have ha (n : ℕ) : MemLp (a n) 2 ν := by
    have hMeas : Measurable (a n) := (periodHeat4Real_measurable _ _).comp (measurable_const.sub measurable_id)
    refine MemLp.of_bound hMeas.aestronglyMeasurable (M * ((s n)⁻¹ ^ 2 + (L n)⁻¹ ^ 4)) ?_
    exact .of_forall fun y => by
      rw [Real.norm_of_nonneg (periodHeat4Real_nonneg _ _ _)]
      exact hKernel (hL₀ n) (hs₀ n) (x - y)
  have hBound (y : Coordinates 4) : ‖b y‖ ≤ ((4 * Real.pi * t) ^ 2)⁻¹ := by
    rw [Real.norm_of_nonneg (euclideanHeat4_nonneg _ _)]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (squareSum_nonneg _)) (by positivity)))
  have hb : MemLp b 2 ν := MemLp.of_bound
    ((euclideanHeat4_measurable t).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      _ (.of_forall hBound)
  let K := ((4 * Real.pi * t) ^ 2)⁻¹
  let C := M * ((t / 2)⁻¹ ^ 2 + 1) + K
  have hC : 0 ≤ C := by dsimp only [C,K]; positivity
  have hTime : ∀ᶠ n in atTop, t / 2 ≤ s n := by
    filter_upwards [(Metric.tendsto_nhds.mp hs) (t / 2) (by positivity)] with n hn
    rw [Real.dist_eq,abs_lt] at hn
    linarith only [hn.1]
  have hLarge := (tendsto_atTop.1 hL) 1
  have hUniform : ∀ᶠ n in atTop, ∀ᵐ y ∂ν, ‖a n y - b y‖ ≤ C := by
    filter_upwards [hTime,hLarge] with n hn hLn
    refine .of_forall fun y => (norm_sub_le _ _).trans (add_le_add ?_ (hBound y))
    rw [Real.norm_of_nonneg (periodHeat4Real_nonneg _ _ _)]
    refine (hKernel (hL₀ n) (hs₀ n) (x - y)).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hM)
    · exact pow_le_pow_left₀ (inv_nonneg.mpr (hs₀ n).le) (inv_anti₀ (half_pos ht) hn) 2
    · simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (hL₀ n).le) (inv_le_one_of_one_le₀ hLn) 4
  have hPoint : ∀ᵐ y ∂ν, Tendsto (fun n => a n y) atTop (𝓝 (b y)) :=
    .of_forall fun y => tendsto_periodHeat4Real_of_growing_period_and_time hL hs ht (x - y)
  have hLocal := tendsto_toLp_of_uniform_bound a b ha hb hC hUniform hPoint
  let I := extendRestrictedL2 (volume : Measure (Coordinates 4)) hE.measurableSet
  let φ (n : ℕ) := I ((ha n).toLp (a n))
  let ψ := I (hb.toLp b)
  have hCont : Tendsto φ atTop (𝓝 ψ) := (I.continuous.tendsto (hb.toLp b)).comp hLocal
  have hPair := tendsto_inner_of_strong_left_weak_right hB (.of_forall hU) hCont hWeak
  have hTesting (q : Coordinates 4 → ℝ) (hQ : MemLp q 2 ν) (w : EuclideanRealL2) :
      ⟪I (hQ.toLp q),w⟫_ℝ = ∫ y in E, q y * w y := by
    have hQ' : ⇑(I (hQ.toLp q)) =ᵐ[(volume : Measure (Coordinates 4))] E.indicator q :=
      (extendRestrictedL2_coe volume hE.measurableSet (hQ.toLp q)).trans
        ((ae_eq_restrict_iff_indicator_ae_eq hE.measurableSet).1 hQ.coeFn_toLp)
    rw [MeasureTheory.L2.inner_def,← integral_indicator hE.measurableSet]
    apply integral_congr_ae
    filter_upwards [hQ'] with y hy
    change ⟪I (hQ.toLp q) y,w y⟫_ℝ = _
    rw [hy,RCLike.inner_apply',RCLike.conj_to_real]
    by_cases h : y ∈ E
    · rw [indicator_of_mem h,indicator_of_mem h]
    · rw [indicator_of_not_mem h,indicator_of_not_mem h,zero_mul]
  have hLimit : ⟪ψ,v⟫_ℝ = ∫ y in E, b y * v y := hTesting b hb v
  rw [hLimit] at hPair
  refine hPair.congr' (.of_forall fun n => ?_)
  exact hTesting (a n) (ha n) (u n)

private theorem integral_norm_on_compact_le (E : Set (Coordinates 4)) (hE : IsCompact E) (u : EuclideanRealL2) :
    (∫ y in E, ‖u y‖) ≤ Real.sqrt ((volume : Measure (Coordinates 4)).real E) * ‖u‖ := by
  let ν : Measure (Coordinates 4) := volume.restrict E
  letI : IsFiniteMeasure ν := ⟨by
    change (volume.restrict E) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hE.measure_lt_top⟩
  have hConj : (2 : ℝ).HolderConjugate (2 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hu : MemLp (fun x : Coordinates 4 => ‖u x‖) 2 ν := ((Lp.memLp u).norm).restrict E
  have hOne : MemLp (fun _ : Coordinates 4 => (1 : ℝ)) 2 ν := memLp_const _
  have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hu' : MemLp (fun x : Coordinates 4 => ‖u x‖) (ENNReal.ofReal (2 : ℝ)) ν := by rw [hTwo]; exact hu
  have hOne' : MemLp (fun _ : Coordinates 4 => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) ν := by rw [hTwo]; exact hOne
  have hHo := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hConj
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => zero_le_one)
    hu' hOne'
  have hTotal : (∫ x : Coordinates 4, ‖u x‖ ^ 2) = ‖u‖ ^ 2 := by
    calc
      _ = ⟪u,u⟫_ℝ := by
        rw [MeasureTheory.L2.inner_def]
        exact integral_congr_ae (.of_forall fun x => (real_inner_self_eq_norm_sq (u x)).symm)
      _ = _ := real_inner_self_eq_norm_sq u
  have hSq : (∫ x : Coordinates 4, ‖u x‖ ^ 2 ∂ν) ≤ ‖u‖ ^ 2 :=
    (integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => sq_nonneg _)
      ((Lp.memLp u).integrable_norm_pow (p := 2) (by decide))).trans_eq hTotal
  have hH : (∫ x : Coordinates 4, ‖u x‖ ∂ν) ≤
      Real.sqrt (∫ x : Coordinates 4, ‖u x‖ ^ (2 : ℕ) ∂ν) * Real.sqrt ((volume : Measure (Coordinates 4)).real E) := by
    simpa only [mul_one,one_pow,Real.sqrt_eq_rpow,show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast,setIntegral_const,smul_eq_mul,ν] using hHo
  refine hH.trans ?_
  rw [mul_comm _ ‖u‖]
  exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hSq).trans_eq (Real.sqrt_sq (norm_nonneg u)))
    (Real.sqrt_nonneg _)

private theorem norm_integral_compact_heat_row_le
    (E : Set (Coordinates 4)) (hE : IsCompact E)
    (q : Coordinates 4 → ℝ) {M : ℝ} (hM : 0 ≤ M) (hq : ∀ y, ‖q y‖ ≤ M) (u : EuclideanRealL2) :
    ‖∫ y in E, q y * u y‖ ≤ M * Real.sqrt ((volume : Measure (Coordinates 4)).real E) * ‖u‖ := by
  let ν : Measure (Coordinates 4) := volume.restrict E
  letI : IsFiniteMeasure ν := ⟨by
    change (volume.restrict E) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hE.measure_lt_top⟩
  have hInt : Integrable (fun y : Coordinates 4 => ‖u y‖) ν :=
    ((Lp.memLp u).restrict (s := E)).norm.integrable (by norm_num)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (hInt.const_mul M) (.of_forall fun y => ?_)).trans ?_)
  · change ‖q y * u y‖ ≤ M * ‖u y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hq y) (norm_nonneg _)
  · rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_norm_on_compact_le E hE u) hM

/-- In the actual periodic heat kernel, both spatial cutoffs can be
kept in place while passing from weak input convergence to strong output
convergence in local (L^2). -/
theorem tendsto_rare_localHeat_strong
    (L s : ℕ → ℝ) (hL₀ : ∀ n, 0 < L n) (hs₀ : ∀ n, 0 < s n) {t : ℝ} (ht : 0 < t)
    (hL : Tendsto L atTop atTop) (hs : Tendsto s atTop (𝓝 t))
    (E A : Set (Coordinates 4)) (hE : IsCompact E) (hA : IsCompact A)
    (u : ℕ → EuclideanRealL2) (v : EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ g : EuclideanRealL2, Tendsto (fun n => ⟪g,u n⟫_ℝ) atTop (𝓝 ⟪g,v⟫_ℝ)) :
    let ν := (volume : Measure (Coordinates 4)).restrict A
    let a (n : ℕ) (x : Coordinates 4) := ∫ y in E, periodHeat4Real (L n) (s n) (x - y) * u n y
    let b (x : Coordinates 4) := ∫ y in E, euclideanHeat4 t (x - y) * v y
    ∃ (ha : ∀ n, MemLp (a n) 2 ν) (hb : MemLp b 2 ν),
      Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (hb.toLp b)) := by
  intro ν a b
  letI : IsFiniteMeasure ν := ⟨by
    change (volume.restrict A) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hA.measure_lt_top⟩
  obtain ⟨M,hM,hKernel⟩ := periodHeat4Real_uniform
  let H := Real.sqrt ((volume : Measure (Coordinates 4)).real E)
  let K := ((4 * Real.pi * t) ^ 2)⁻¹
  let C := M * ((t / 2)⁻¹ ^ 2 + 1) * H * B + K * H * ‖v‖
  have hC : 0 ≤ C := by dsimp only [C,H,K]; positivity
  have hMeas {k : Coordinates 4 → ℝ} (hk : Measurable k) (w : EuclideanRealL2) :
      StronglyMeasurable (fun x : Coordinates 4 => ∫ y in E, k (x - y) * w y) :=
    (((hk.comp (measurable_fst.sub measurable_snd)).mul
      ((Lp.stronglyMeasurable w).measurable.comp measurable_snd)).stronglyMeasurable).integral_prod_right'
  have hA' (n : ℕ) (x : Coordinates 4) :
      ‖a n x‖ ≤ (M * ((s n)⁻¹ ^ 2 + (L n)⁻¹ ^ 4)) * H * ‖u n‖ :=
    norm_integral_compact_heat_row_le E hE (fun y => periodHeat4Real (L n) (s n) (x - y))
      (by positivity) (fun y => by
        rw [Real.norm_of_nonneg (periodHeat4Real_nonneg _ _ _)]
        exact hKernel (hL₀ n) (hs₀ n) (x - y)) (u n)
  have hB' (x : Coordinates 4) : ‖b x‖ ≤ K * H * ‖v‖ :=
    norm_integral_compact_heat_row_le E hE (fun y => euclideanHeat4 t (x - y))
      (by dsimp only [K]; positivity) (fun y => by
        rw [Real.norm_of_nonneg (euclideanHeat4_nonneg _ _)]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (squareSum_nonneg _)) (by positivity)))) v
  have ha (n : ℕ) : MemLp (a n) 2 ν :=
    MemLp.of_bound (hMeas (periodHeat4Real_measurable _ _) (u n)).aestronglyMeasurable _ (.of_forall (hA' n))
  have hb : MemLp b 2 ν :=
    MemLp.of_bound (hMeas (euclideanHeat4_measurable _) v).aestronglyMeasurable _ (.of_forall hB')
  have hTime : ∀ᶠ n in atTop, t / 2 ≤ s n := by
    filter_upwards [(Metric.tendsto_nhds.mp hs) (t / 2) (by positivity)] with n hn
    rw [Real.dist_eq,abs_lt] at hn
    linarith only [hn.1]
  have hBound : ∀ᶠ n in atTop, ∀ᵐ x ∂ν, ‖a n x - b x‖ ≤ C := by
    filter_upwards [hTime,(tendsto_atTop.1 hL) 1] with n hn hLn
    refine .of_forall fun x => (norm_sub_le _ _).trans (add_le_add ((hA' n x).trans ?_) (hB' x))
    have h₁ : (s n)⁻¹ ^ 2 ≤ (t / 2)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hs₀ n).le) (inv_anti₀ (half_pos ht) hn) 2
    have h₂ : (L n)⁻¹ ^ 4 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (hL₀ n).le) (inv_le_one_of_one_le₀ hLn) 4
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hM)
      (Real.sqrt_nonneg _)) (hU n) (norm_nonneg _) (by positivity)
  exact ⟨ha,hb,tendsto_toLp_of_uniform_bound a b ha hb hC hBound (.of_forall fun x =>
    tendsto_rare_localHeat_pairing L s hL₀ hs₀ ht hL hs E hE x u v hB hU hWeak)⟩

end FixedMass
