import PAM4D.PhysicalGaussianPairing
import PAM4D.GaussianMoment
import PAM4D.WeakCharacteristic
import PAM4D.StochasticGaussianBlocks

/-! Characteristic functions of the Gaussian response and the finite
observable block-to-field comparison used in the numerical limit. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal InnerProductSpace Topology

noncomputable section

namespace PAM4D

private theorem constantWick_eq_gaussianFactorialMoment {I : Type*} [LinearOrder I] (v : ℝ) :
    ∀ (n : ℕ) (s : Finset I), s.card = n → uvRealWickSum (fun _ _ ↦ v) s = gaussianFactorialMoment v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs
    cases n with
    | zero =>
      rw [Finset.card_eq_zero.mp hs,uvRealWickSum]
      simp [gaussianFactorialMoment]
    | succ n =>
      have h : s.Nonempty := Finset.card_pos.mp (by omega)
      let i := s.min' h
      have hi : i ∈ s := Finset.min'_mem s h
      rw [uvRealWickSum,dif_pos h]
      change (∑ j ∈ (s.erase i).attach, v * uvRealWickSum (fun _ _ ↦ v) ((s.erase i).erase j.1)) = _
      cases n with
      | zero =>
        have he : (s.erase i).attach = ∅ := Finset.card_eq_zero.mp (by
          rw [Finset.card_attach,Finset.card_erase_of_mem hi,hs])
        rw [he,Finset.sum_empty]
        simpa only [zero_add, mul_zero] using (gaussianFactorialMoment_odd v 0).symm
      | succ n =>
        have hr (j : ↥(s.erase i)) : uvRealWickSum (fun _ _ ↦ v) ((s.erase i).erase j.1) =
            gaussianFactorialMoment v n := ih n (by omega) _ (by
              rw [Finset.card_erase_of_mem j.2,Finset.card_erase_of_mem hi,hs]
              omega)
        simp only [hr,Finset.sum_const,nsmul_eq_mul,Finset.card_attach,Finset.card_erase_of_mem hi,hs]
        rw [show n.succ.succ-1 = n+1 by omega, gaussianFactorialMoment_recurrence v n]
        push_cast
        ring

/-- A white-noise test has exactly the centered characteristic function
with the squared physical L² norm as its variance. -/
theorem WhiteNoiseLaw.testedCharacteristic_evaluate {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {ρ : Measure X} (W : WhiteNoiseLaw ρ P) (f : Lp ℝ 2 ρ) (t : ℝ) :
    testedCharacteristic P (W.evaluate f) t = centeredGaussianChar (‖f‖ ^ 2) t := by
  have hI (r : ℕ) : Integrable (fun ω ↦ W.evaluate f ω ^ r) P := by
    refine ((W.integrable_even_abs f r).add (integrable_const 1)).mono'
      ((W.measurable_evaluate f).pow_const r).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [norm_pow,Real.norm_eq_abs]
    by_cases h : |W.evaluate f ω| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _))
    · exact (pow_le_pow_right₀ (le_of_not_ge h) (by omega : r ≤ 2*r)).trans (le_add_of_nonneg_right zero_le_one)
  have hM (r : ℕ) : (∫ ω, W.evaluate f ω ^ r ∂P) = gaussianFactorialMoment (‖f‖ ^ 2) r := by
    have h := W.integral_Wick (fun _ : Fin r ↦ f) Finset.univ
    rw [real_inner_self_eq_norm_sq] at h
    rw [constantWick_eq_gaussianFactorialMoment (‖f‖^2) r (Finset.univ : Finset (Fin r)) (by simp)] at h
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  have hLim (r : ℕ) : Tendsto (fun _ : ℕ ↦ ∫ ω, W.evaluate f ω ^ r ∂P) atTop
      (𝓝 (gaussianFactorialMoment (‖f‖ ^ 2) r)) := by
    simp only [hM]
    exact tendsto_const_nhds
  have h := tendsto_testedCharacteristic_of_gaussianFactorialMoments (X := fun _ ↦ W.evaluate f)
    (fun _ ↦ W.measurable_evaluate f) (fun _ ↦ hI) hLim t
  exact tendsto_nhds_unique tendsto_const_nhds h

set_option maxHeartbeats 850000 in
/-- From literal fixed-degree cumulants to the numerical time-tested
characteristic function. The mass-one comparison, degree tails, and
full covariance are stated as estimates on the actual observations. -/
theorem numericalScalar_tendsto_characteristic_of_blocks {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → ℝ} (hg : Tendsto g l (𝓝 0))
    {Y X : ι → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hApproxInt : ∀ᶠ i in l, Integrable (fun ω ↦ Y i ω - X i ω) P)
    (hApprox : Tendsto (fun i ↦ ∫ ω, |Y i ω - X i ω| ∂P) l (𝓝 0))
    (coeff : ∀ K : ℕ, ι → Fin (K+1) → Ω → ℝ) (C : ℕ → ℕ → ℝ) (D : ℕ → ℝ)
    (q₁ q₂ : ℕ → ℝ) (hq₁ : Tendsto q₁ atTop (𝓝 0)) (hq₂ : Tendsto q₂ atTop (𝓝 0))
    (v : ι → ℝ) {v₀ : ℝ} (hv₀ : 0 ≤ v₀) (hv : Tendsto v l (𝓝 v₀)) (t : ℝ) :
    let B (K : ℕ) (i : ι) (ω : Ω) := (g i)⁻¹ * ∑ d, coeff K i d ω
    (∀ K i, Measurable (B K i)) →
    (∀ K i r, Integrable (fun ω ↦ B K i ω ^ r) P) →
    (∀ K i, (∫ ω, B K i ω ∂P) = 0) →
    (∀ K i, (∫ ω, B K i ω ^ 2 ∂P) ≤ D K) →
    (∀ K k, 3 ≤ k → ∀ᶠ i in l, g i ≠ 0 ∧ ∀ a : Fin k → Fin (K+1),
      (∀ (p : Setoid (Fin k)) (b : Quotient p),
        Integrable (fun ω ↦ ∏ u : UVDependentBlock p b, (coeff K i (a u.1) ω : ℂ)) P) ∧
      ‖uvOrderedCumulant P (fun z ω ↦ (coeff K i (a z) ω : ℂ))‖ ≤ C K k * (g i ^ 2) ^ (k - 1)) →
    (∀ K, ∀ᶠ i in l, Integrable (fun ω ↦ X i ω - B K i ω) P ∧
      (∫ ω, |X i ω - B K i ω| ∂P) ≤ q₁ K) →
    (∀ K, ∀ᶠ i in l, |(∫ ω, B K i ω ^ 2 ∂P) - v i| ≤ q₂ K) →
    Tendsto (fun i ↦ testedCharacteristic P (Y i) t) l (𝓝 (centeredGaussianChar v₀ t)) := by
  intro B hB hBI hMean hVar hHigher hTail hVarTail
  have hBlock (K : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in l,
      ‖testedCharacteristic P (B K i) t - centeredGaussianChar (∫ ω, B K i ω ^ 2 ∂P) t‖ < δ := by
    have h := realTestedDegreeBlock_uniform_gaussian (P := P) (J := Unit) (by omega : 0 < K+1)
      hg (C := C K) (D := D K) t (fun i _ ↦ coeff K i)
      (fun i _ ↦ hB K i) (fun i _ r ↦ hBI K i r) (fun i _ ↦ hMean K i) (fun i _ ↦ hVar K i)
      (fun k hk ↦ (hHigher K k hk).mono fun _ hi ↦ ⟨hi.1,fun _ ↦ hi.2⟩) δ hδ
    exact h.mono (fun _ hi ↦ hi ())
  have hFull (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in l, |v i - v₀| < δ := by
    have h := Metric.tendsto_nhds.mp hv δ hδ
    simpa only [dist_eq_norm,Real.norm_eq_abs] using h
  have hXlim : Tendsto (fun i ↦ testedCharacteristic P (X i) t) l (𝓝 (centeredGaussianChar v₀ t)) := by
    have h := uniform_gaussian_of_degreeBlocks (μ := P) (P := Unit) (t := t) (a := q₁) (b := q₂)
      (X := fun i _ ↦ X i) (block := fun K i _ ↦ B K i)
      (vBlock := fun K i _ ↦ ∫ ω, B K i ω ^ 2 ∂P) (vFull := fun i _ ↦ v i) (vModel := fun _ _ ↦ v₀)
      (fun i _ ↦ hX i) (fun K i _ ↦ hB K i) hq₁ hq₂
      (fun K ↦ (hTail K).mono fun _ hi _ ↦ hi)
      (fun K ↦ (hVarTail K).mono fun _ hi _ ↦ ⟨integral_nonneg (fun _ ↦ sq_nonneg _),hv₀,hi⟩)
      (fun δ hδ ↦ (hFull δ hδ).mono fun _ hi _ ↦ hi)
      (fun K δ hδ ↦ (hBlock K δ hδ).mono fun _ hi _ ↦ hi)
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    simpa only [dist_eq_norm] using (h δ hδ).mono (fun _ hi ↦ hi ())
  have hE := hApprox.const_mul |t|
  rw [mul_zero] at hE
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hApproxInt,hE.eventually (Iio_mem_nhds (half_pos hδ)),
    Metric.tendsto_nhds.mp hXlim (δ/2) (half_pos hδ)] with i hi hiE hXc
  have htri := norm_sub_le (testedCharacteristic P (Y i) t - testedCharacteristic P (X i) t)
    (centeredGaussianChar v₀ t - testedCharacteristic P (X i) t)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (centeredGaussianChar v₀ t)] at htri
  rw [dist_eq_norm] at hXc ⊢
  have hcomp := norm_testedCharacteristic_sub_le (hY i) (hX i) hi t
  exact htri.trans_lt (by linarith)

/-- Put finitely many real observations into their Euclidean Hilbert space. -/
def finiteFourierObservations {Ω I : Type*} [Fintype I] (T : I → Ω → ℝ) (ω : Ω) :
    EuclideanSpace ℝ I := (EuclideanSpace.equiv I ℝ).symm (fun i ↦ T i ω)

@[simp] theorem finiteFourierObservations_apply {Ω I : Type*} [Fintype I]
    (T : I → Ω → ℝ) (ω : Ω) (i : I) : finiteFourierObservations T ω i = T i ω := rfl

theorem finiteFourierObservations_measurable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {T : I → Ω → ℝ} (hT : ∀ i, Measurable (T i)) : Measurable (finiteFourierObservations T) :=
  (EuclideanSpace.equiv I ℝ).symm.continuous.measurable.comp (measurable_pi_lambda _ hT)

private theorem measure_norm_tail_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure Ω) {X : Ω → E} (hX : Measurable X)
    {R : ℝ} (hR : 0 < R) :
    μ {ω | R < ‖X ω‖} ≤ (∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ 2) ∂μ) / ENNReal.ofReal (R ^ 2) := by
  refine (measure_mono (show {ω | R < ‖X ω‖} ⊆ {ω | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖X ω‖ ^ 2)} from
    fun ω hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR.le hω.le 2))).trans ?_
  exact meas_ge_le_lintegral_div (hX.norm.pow_const 2).ennreal_ofReal.aemeasurable
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hR)).ne' ENNReal.ofReal_ne_top

private theorem whiteNoise_finiteFourierObservations_energy {Ω X I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [Fintype I] {μ : Measure Ω} {ρ : Measure X}
    (W : WhiteNoiseLaw ρ μ) (b : I → Lp ℝ 2 ρ) :
    (∫⁻ ω, ENNReal.ofReal (‖finiteFourierObservations (fun i ↦ W.evaluate (b i)) ω‖ ^ 2) ∂μ) =
      ∑ i, ENNReal.ofReal (‖b i‖ ^ 2) := by
  simp_rw [PiLp.norm_sq_eq_of_L2,finiteFourierObservations_apply,Real.norm_eq_abs,sq_abs,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  rw [lintegral_finset_sum _ (fun i _ ↦ ((W.measurable_evaluate (b i)).pow_const 2).ennreal_ofReal)]
  exact Finset.sum_congr rfl fun i _ ↦ W.jointEvaluation_lintegral_sq (b i) _ .rfl

set_option maxHeartbeats 650000 in
/-- Finite Fourier observations converge jointly once the actual scalar
block comparisons have supplied the response variances and a common
second-moment bound. The Gaussian vector is evaluated on one noise. -/
theorem numericalFiniteObservations_tendsto_of_characteristic {Ω X ι I : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [Fintype I] {l : Filter ι} (P : ProbabilityMeasure Ω)
    {ρ : Measure X} (W : WhiteNoiseLaw ρ (P : Measure Ω))
    (b : I → Lp ℝ 2 ρ) {Y : ι → Ω → EuclideanSpace ℝ I} (hY : ∀ i, Measurable (Y i))
    {H : Ω → EuclideanSpace ℝ I} (hH : Measurable H)
    (hResp : H =ᵐ[(P : Measure Ω)] finiteFourierObservations (fun i ↦ W.evaluate (b i)))
    {C : ℝ≥0∞} (hC : C < ∞)
    (hEnergy : ∀ᶠ i in l, (∫⁻ ω, ENNReal.ofReal (‖Y i ω‖ ^ 2) ∂(P : Measure Ω)) ≤ C)
    (hChar : ∀ q : EuclideanSpace ℝ I, Tendsto (fun i ↦ testedCharacteristic (P : Measure Ω)
      (fun ω ↦ ⟪Y i ω,q⟫_ℝ) 1) l (𝓝 (centeredGaussianChar (‖∑ j, q j • b j‖ ^ 2) 1))) :
    ConvergesInLaw P l hY hH := by
  let Λ := ∑ j : I, ENNReal.ofReal (‖b j‖ ^ 2)
  have hΛ : Λ < ∞ := ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have hHbound : (∫⁻ ω, ENNReal.ofReal (‖H ω‖^2) ∂(P : Measure Ω)) = Λ :=
    (lintegral_congr_ae (hResp.mono fun ω hω ↦ congrArg (fun x ↦ ENNReal.ofReal (‖x‖^2)) hω)).trans
      (whiteNoise_finiteFourierObservations_energy W b)
  refine ConvergesInLaw.of_dense_testedCharacteristic P hY hH (D := univ) dense_univ ?_ (fun q _ ↦ ?_)
  · intro δ hδ
    let M := C + Λ
    have hM : M < ∞ := ENNReal.add_lt_top.mpr ⟨hC,hΛ⟩
    let e := min δ 1
    have he : 0 < e := lt_min hδ zero_lt_one
    have heTop : e ≠ ∞ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)
    have heR : 0 < e.toReal := ENNReal.toReal_pos he.ne' heTop
    let R := Real.sqrt ((M.toReal+1)/e.toReal)
    have hR : 0 < R := Real.sqrt_pos_of_pos (div_pos (by positivity) heR)
    have hSq : R^2 * e.toReal = M.toReal + 1 := by
      rw [show R^2 = (M.toReal+1)/e.toReal from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ heR.ne']
    have hDiv : M / ENNReal.ofReal (R^2) ≤ e := by
      apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hR)).ne' ENNReal.ofReal_ne_top).2
      rw [← ENNReal.ofReal_toReal hM.ne,← ENNReal.ofReal_toReal heTop,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,mul_comm,hSq]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    have hSet (Z : Ω → EuclideanSpace ℝ I) : Z ⁻¹' (Metric.closedBall 0 R)ᶜ = {ω | R < ‖Z ω‖} := by
      ext ω
      simp only [mem_preimage,mem_compl_iff,Metric.mem_closedBall,dist_zero_right,not_le,mem_setOf_eq]
    refine ⟨Metric.closedBall 0 R,isCompact_closedBall _ _,?_,?_⟩
    · have hTail := measure_norm_tail_le (P : Measure Ω) hH hR
      rw [hHbound] at hTail
      rw [hSet H]
      exact hTail.trans ((ENNReal.div_le_div_right (le_add_of_nonneg_left (zero_le C)) _).trans (hDiv.trans (min_le_left _ _)))
    · filter_upwards [hEnergy] with i hi
      have hTail := measure_norm_tail_le (P : Measure Ω) (hY i) hR
      rw [hSet (Y i)]
      exact hTail.trans ((ENNReal.div_le_div_right (hi.trans (le_add_of_nonneg_right (zero_le Λ))) _).trans
        (hDiv.trans (min_le_left _ _)))
  · have hE : (fun ω ↦ ⟪H ω,q⟫_ℝ) =ᵐ[(P : Measure Ω)] W.evaluate (∑ j, q j • b j) := by
      have hL := W.ae_evaluate_finset_smul Finset.univ (fun j ↦ q j) b
      filter_upwards [hResp,hL] with ω hω hLω
      rw [hω,PiLp.inner_apply]
      simpa only [finiteFourierObservations_apply,RCLike.inner_apply',RCLike.star_def,RCLike.conj_to_real,
        mul_comm (W.evaluate (b _) ω)] using hLω
    have hT : testedCharacteristic (P : Measure Ω) (fun ω ↦ ⟪H ω,q⟫_ℝ) 1 =
        centeredGaussianChar (‖∑ j, q j • b j‖^2) 1 := by
      unfold testedCharacteristic
      have hW := W.testedCharacteristic_evaluate (∑ j, q j • b j) 1
      unfold testedCharacteristic at hW
      rw [← hW]
      exact integral_congr_ae (hE.mono fun ω hω ↦
        congrArg (fun r : ℝ ↦ Complex.exp (((1 * r : ℝ) : ℂ) * Complex.I)) hω)
    rw [hT]
    exact hChar q

end PAM4D
