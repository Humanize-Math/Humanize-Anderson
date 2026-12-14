import PAM4D.Main
import PAM4D.Gaussian
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-!
# Characteristic functions and tight laws

Approximation on a common compact set is followed by a scalar polynomial
approximation of clipping. The latter keeps the approximants uniformly
bounded on the complement of the compact set as well.
-/

open BoundedContinuousFunction Filter MeasureTheory RCLike Real RealInnerProductSpace Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section
namespace PAM4D

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem boundedSubalgebra_compact_approximation
    {A : Subalgebra ℝ (E →ᵇ ℝ)} (hA : (A.map (toContinuousMapₐ ℝ)).SeparatesPoints)
    (f : E →ᵇ ℝ) {K : Set E} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ g ∈ A, ‖g‖ ≤ ‖f‖ + η ∧ ∀ x ∈ K, ‖g x - f x‖ ≤ 2 * η := by
  obtain ⟨g, hg, hApprox⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hA f hK hη
  obtain ⟨v, hv, rfl⟩ := Subalgebra.mem_map.mp hg
  let clip (x : ℝ) := max (-‖f‖) (min ‖f‖ x)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  let s := Icc (-‖v‖) ‖v‖
  let φ : C(s, ℝ) := ⟨fun x ↦ clip x, hclip.comp continuous_subtype_val⟩
  haveI : CompactSpace s := isCompact_iff_compactSpace.mp isCompact_Icc
  have hm := continuousMap_mem_polynomialFunctions_closure (-‖v‖) ‖v‖ φ
  have hm' : φ ∈ closure (polynomialFunctions s : Set C(s, ℝ)) := hm
  obtain ⟨w, hw, hwφ⟩ := Metric.mem_closure_iff.mp hm' η hη
  obtain ⟨p, _, rfl⟩ := hw
  let g := Polynomial.aeval v p
  have hg : g ∈ A := by
    rw [show g = ((Polynomial.aeval (⟨v, hv⟩ : A) p : A) : E →ᵇ ℝ) from
      (Polynomial.aeval_subalgebra_coe p A ⟨v, hv⟩).symm]
    exact SetLike.coe_mem _
  have happ (x : E) : ‖g x - clip (v x)‖ < η := by
    have hx : v x ∈ s := abs_le.mp (by simpa only [Real.norm_eq_abs] using norm_coe_le_norm v x)
    have hp := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn s - φ) ⟨v x, hx⟩
    have hnorm : ‖p.toContinuousMapOn s - φ‖ < η := by
      simpa only [dist_eq_norm, norm_sub_rev] using hwφ
    let eval := (ContinuousMap.evalAlgHom ℝ ℝ x).comp (toContinuousMapₐ ℝ)
    have heval : g x = p.eval (v x) := by
      change eval (Polynomial.aeval v p) = _
      rw [← AlgHom.comp_apply, ← Polynomial.aeval_algHom, Polynomial.coe_aeval_eq_eval]
      rfl
    rw [heval]
    simpa [φ] using hp.trans_lt hnorm
  have hclipBound (x : ℝ) : ‖clip x‖ ≤ ‖f‖ := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [norm_nonneg f]) (min_le_left _ _)⟩
  have hclipFix (x : E) : clip (f x) = f x := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (by simpa only [Real.norm_eq_abs] using norm_coe_le_norm f x)
    simp [clip, h₁, h₂]
  have hclipLip : LipschitzWith 1 clip :=
    (LipschitzWith.id.const_min ‖f‖).const_max (-‖f‖)
  refine ⟨g, hg, (BoundedContinuousFunction.norm_le (by positivity)).2 (fun x ↦ ?_), ?_⟩
  · have h := norm_add_le (g x - clip (v x)) (clip (v x))
    rw [sub_add_cancel] at h
    exact h.trans
      ((add_le_add (happ x).le (hclipBound (v x))).trans_eq (add_comm _ _))
  · intro x hx
    have hLip := hclipLip.dist_le_mul (v x) (f x)
    rw [hclipFix, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hLip
    have hnear : ‖v x - f x‖ ≤ η := (hApprox x hx).le
    exact (norm_sub_le_norm_sub_add_norm_sub _ (clip (v x)) _).trans
      ((add_le_add (happ x).le (hLip.trans hnear)).trans_eq (by ring))

private theorem boundedSubalgebra_integral_error (f g : E →ᵇ ℝ) {K : Set E} (hK : MeasurableSet K)
    {η : ℝ} (hη : 0 ≤ η) (hNorm : ‖g‖ ≤ ‖f‖ + η) (hApprox : ∀ x ∈ K, ‖g x - f x‖ ≤ 2 * η)
    (μ : ProbabilityMeasure E) :
    ‖(∫ x, g x ∂(μ : Measure E)) - ∫ x, f x ∂(μ : Measure E)‖ ≤
      2 * η + (2 * ‖f‖ + η) * ((μ : Measure E) Kᶜ).toReal := by
  have hInt : Integrable (fun x ↦ g x - f x) (μ : Measure E) :=
    (integrable _ g).sub (integrable _ f)
  rw [← integral_sub (integrable _ g) (integrable _ f)]
  let a := ∫ x, g x - f x ∂(μ : Measure E)
  let b := ∫ x in K, g x - f x ∂(μ : Measure E)
  have h := norm_add_le (a - b) b
  rw [sub_add_cancel] at h
  refine h.trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hApprox).trans ?_
    have hM : ((μ : Measure E) K).toReal ≤ 1 := by
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
        (by simpa using (measure_mono (μ := (μ : Measure E)) (subset_univ K)))
    exact mul_le_of_le_one_right (by positivity) hM
  · have hPoint (x : E) : ‖g x - f x‖ ≤ 2 * ‖f‖ + η :=
      (norm_sub_le _ _).trans (by have := norm_coe_le_norm g x; have := norm_coe_le_norm f x; linarith)
    simpa only [Measure.real_def, mul_comm] using
      norm_integral_sub_setIntegral_le (Eventually.of_forall hPoint) hK hInt

/-- Compact containment and convergence on a separating algebra imply
weak convergence along the same filter. -/
theorem probabilityMeasure_tendsto_of_subalgebra {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    {A : Subalgebra ℝ (E →ᵇ ℝ)} (hA : (A.map (toContinuousMapₐ ℝ)).SeparatesPoints)
    (hTight : ∀ δ > (0 : ℝ≥0∞), ∃ K : Set E, IsCompact K ∧ (ν : Measure E) Kᶜ ≤ δ ∧
      ∀ᶠ i in l, (μ i : Measure E) Kᶜ ≤ δ)
    (hInt : ∀ g ∈ A, Tendsto (fun i ↦ ∫ x, g x ∂(μ i : Measure E)) l
      (𝓝 (∫ x, g x ∂(ν : Measure E)))) : Tendsto μ l (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / 12
  let δ := η / (2 * ‖f‖ + η + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hComp, hν, hμ⟩ := hTight (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨g, hg, hgnorm, hge⟩ := boundedSubalgebra_compact_approximation hA f hComp hη
  have hE (P : ProbabilityMeasure E) (hP : (P : Measure E) Kᶜ ≤ ENNReal.ofReal δ) :
      dist (∫ x, g x ∂(P : Measure E)) (∫ x, f x ∂(P : Measure E)) ≤ 3 * η := by
    rw [dist_eq_norm]
    refine (boundedSubalgebra_integral_error f g hComp.isClosed.measurableSet hη.le hgnorm hge P).trans ?_
    have hM := ENNReal.toReal_le_of_le_ofReal hδ.le hP
    have hSmall : (2 * ‖f‖ + η) * δ ≤ η := by
      dsimp [δ]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [hη.le]
    linarith only [hSmall, mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 2 * ‖f‖ + η)]
  filter_upwards [hμ, Metric.tendsto_nhds.mp (hInt g hg) (ε / 2) (by positivity)] with i hi hgi
  calc
    _ ≤ dist (∫ x, f x ∂(μ i : Measure E)) (∫ x, g x ∂(μ i : Measure E)) +
        (dist (∫ x, g x ∂(μ i : Measure E)) (∫ x, g x ∂(ν : Measure E)) +
          dist (∫ x, g x ∂(ν : Measure E)) (∫ x, f x ∂(ν : Measure E))) :=
      (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
    _ < ε := by
      rw [dist_comm (∫ x, f x ∂(μ i : Measure E)) _]
      linarith only [hE (μ i) hi, hgi, hE ν hν, show η = ε / 12 by rfl]

/-- Compact containment and pointwise characteristic convergence identify
the law of a Hilbert-valued limit. -/
theorem probabilityMeasure_tendsto_of_charFun {ι H : Type*} {l : Filter ι}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {μ : ι → ProbabilityMeasure H} {ν : ProbabilityMeasure H}
    (hTight : ∀ δ > (0 : ℝ≥0∞), ∃ K : Set H, IsCompact K ∧ (ν : Measure H) Kᶜ ≤ δ ∧
      ∀ᶠ i in l, (μ i : Measure H) Kᶜ ≤ δ)
    (hChar : ∀ t : H, Tendsto (fun i ↦ charFun (μ i : Measure H) t) l
      (𝓝 (charFun (ν : Measure H) t))) : Tendsto μ l (𝓝 ν) := by
  let A := charPoly (L := (bilinFormOfRealInner : H →ₗ[ℝ] H →ₗ[ℝ] ℝ))
    continuous_probChar continuous_inner
  have hA : (A.map (toContinuousMapStarₐ ℂ)).SeparatesPoints :=
    separatesPoints_charPoly continuous_probChar probChar_ne_one continuous_inner
      (fun v hv ↦ DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩)
  have hComplex (g : H →ᵇ ℂ) (hg : g ∈ A) : Tendsto
      (fun i ↦ ∫ x, g x ∂(μ i : Measure H)) l (𝓝 (∫ x, g x ∂(ν : Measure H))) := by
    obtain ⟨w, hw⟩ := (mem_charPoly g).mp hg
    have hsum (Q : ProbabilityMeasure H) : (∫ x, g x ∂(Q : Measure H)) =
        ∑ t ∈ w.support, w t * charFun (Q : Measure H) t := by
      rw [hw, integral_finset_sum]
      · simp_rw [charFun_eq_integral_probChar, integral_const_mul]
        rfl
      · intro t _
        exact (integrable (Q : Measure H) (innerProbChar t)).const_mul (w t)
    simp_rw [hsum]
    exact tendsto_finset_sum _ (fun t _ ↦ (hChar t).const_mul (w t))
  let Ar := (A.restrictScalars ℝ).comap (ofRealAm.compLeftContinuousBounded ℝ lipschitzWith_ofReal)
  have hAr : (Ar.map (toContinuousMapₐ ℝ)).SeparatesPoints := by
    rw [RCLike.restrict_toContinuousMap_eq_toContinuousMapStar_restrict]
    exact Subalgebra.SeparatesPoints.rclike_to_real hA
  apply probabilityMeasure_tendsto_of_subalgebra hAr hTight
  intro f hf
  let g := (ofRealAm.compLeftContinuousBounded ℝ lipschitzWith_ofReal : (H →ᵇ ℝ) →ₐ[ℝ] (H →ᵇ ℂ)) f
  have hg : g ∈ A := hf
  have hRe (Q : ProbabilityMeasure H) : (∫ x, g x ∂(Q : Measure H)).re =
      ∫ x, f x ∂(Q : Measure H) := by
    change (∫ x, ((f x : ℝ) : ℂ) ∂(Q : Measure H)).re = _
    rw [integral_complex_ofReal (μ := (Q : Measure H)) (f := fun x ↦ f x), Complex.ofReal_re]
  simpa only [Function.comp_def, hRe] using (Complex.continuous_re.tendsto _).comp (hComplex g hg)

private theorem norm_charFun_sub_le_of_closedBall {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    (μ : ProbabilityMeasure H) {K : Set H} (hK : MeasurableSet K) {R : ℝ} (hR : 0 ≤ R)
    (hBound : K ⊆ Metric.closedBall (0 : H) R) (v w : H) :
    ‖charFun (μ : Measure H) v - charFun (μ : Measure H) w‖ ≤
      R * ‖v - w‖ + 2 * ((μ : Measure H) Kᶜ).toReal := by
  let a := innerProbChar v
  let b := innerProbChar w
  let F (x : H) := a x - b x
  have hInt : Integrable F (μ : Measure H) := (integrable _ a).sub (integrable _ b)
  have hNorm (x : H) : ‖F x‖ ≤ 2 := by
    refine (norm_sub_le (a x) (b x)).trans_eq ?_
    simp [a, b, innerProbChar_apply, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hNear (x : H) (hx : x ∈ K) : ‖F x‖ ≤ R * ‖v - w‖ := by
    have h := unit_phase_lipschitz.dist_le_mul ⟪x, v⟫_ℝ ⟪x, w⟫_ℝ
    have hn : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hBound hx
    have he : ‖F x‖ ≤ |⟪x, v - w⟫_ℝ| := by
      simpa only [F, a, b, innerProbChar_apply, dist_eq_norm, NNReal.coe_one, one_mul,
        inner_sub_right, Real.norm_eq_abs] using h
    exact he.trans ((abs_real_inner_le_norm x (v - w)).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
  rw [charFun_eq_integral_innerProbChar, charFun_eq_integral_innerProbChar,
    ← integral_sub (integrable (μ : Measure H) a) (integrable (μ : Measure H) b)]
  change ‖∫ x, F x ∂(μ : Measure H)‖ ≤ _
  let I := ∫ x, F x ∂(μ : Measure H)
  let J := ∫ x in K, F x ∂(μ : Measure H)
  have hTriangle := norm_add_le (I - J) J
  rw [sub_add_cancel] at hTriangle
  refine hTriangle.trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hNear).trans ?_
    apply mul_le_of_le_one_right (mul_nonneg hR (norm_nonneg _))
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (by simpa using measure_mono (μ := (μ : Measure H)) (subset_univ K))
  · simpa only [Measure.real_def, mul_comm] using
      norm_integral_sub_setIntegral_le (Eventually.of_forall hNorm) hK hInt

/-- Tightness permits characteristic tests from any norm-dense set of
representing vectors in the Hilbert space. -/
theorem probabilityMeasure_tendsto_of_dense_charFun {ι H : Type*} {l : Filter ι}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {μ : ι → ProbabilityMeasure H} {ν : ProbabilityMeasure H} {D : Set H} (hD : Dense D)
    (hTight : ∀ δ > (0 : ℝ≥0∞), ∃ K : Set H, IsCompact K ∧ (ν : Measure H) Kᶜ ≤ δ ∧
      ∀ᶠ i in l, (μ i : Measure H) Kᶜ ≤ δ)
    (hChar : ∀ t ∈ D, Tendsto (fun i ↦ charFun (μ i : Measure H) t) l
      (𝓝 (charFun (ν : Measure H) t))) : Tendsto μ l (𝓝 ν) := by
  refine probabilityMeasure_tendsto_of_charFun hTight (fun v ↦ ?_)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hComp, hν, hμ⟩ := hTight (ENNReal.ofReal (ε / 16)) (by positivity)
  obtain ⟨R, hR⟩ := hComp.isBounded.subset_closedBall (0 : H)
  let B := max R 0
  have hB : 0 ≤ B := le_max_right _ _
  have hKb := hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  have hδ : 0 < ε / (8 * (B + 1)) := by positivity
  obtain ⟨w, hw, hwv⟩ := Metric.mem_closure_iff.mp (hD v) _ hδ
  have hClose (P : ProbabilityMeasure H) (hP : (P : Measure H) Kᶜ ≤ ENNReal.ofReal (ε / 16)) :
      dist (charFun (P : Measure H) v) (charFun (P : Measure H) w) ≤ ε / 4 := by
    rw [dist_eq_norm]
    have h := norm_charFun_sub_le_of_closedBall P hComp.isClosed.measurableSet hB hKb v w
    have hTail := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ ε / 16) hP
    have hDist : B * ‖v - w‖ ≤ ε / 8 := by
      rw [dist_eq_norm] at hwv
      refine (mul_le_mul_of_nonneg_left hwv.le hB).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [hε.le]
    linarith only [h, hDist, hTail]
  filter_upwards [hμ, Metric.tendsto_nhds.mp (hChar w hw) (ε / 2) (by positivity)] with i hi hwi
  have h := (dist_triangle (charFun (μ i : Measure H) v) (charFun (μ i : Measure H) w)
    (charFun (ν : Measure H) v)).trans (add_le_add_left (dist_triangle _ (charFun (ν : Measure H) w) _) _)
  rw [dist_comm (charFun (ν : Measure H) w) (charFun (ν : Measure H) v)] at h
  linarith only [h, hClose (μ i) hi, hClose ν hν, hwi]

/-- Apply characteristic identification directly to linear observations
of fields defined on the original probability space. -/
theorem ConvergesInLaw.of_dense_testedCharacteristic {Ω ι H : Type*} {l : Filter ι}
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] (P : ProbabilityMeasure Ω)
    {X : ι → Ω → H} {Y : Ω → H} (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    {D : Set H} (hD : Dense D)
    (hTight : ∀ δ > (0 : ℝ≥0∞), ∃ K : Set H, IsCompact K ∧
      (P : Measure Ω) (Y ⁻¹' Kᶜ) ≤ δ ∧ ∀ᶠ i in l, (P : Measure Ω) (X i ⁻¹' Kᶜ) ≤ δ)
    (hChar : ∀ t ∈ D, Tendsto (fun i ↦ testedCharacteristic (P : Measure Ω)
      (fun ω ↦ ⟪X i ω, t⟫_ℝ) 1) l
      (𝓝 (testedCharacteristic (P : Measure Ω) (fun ω ↦ ⟪Y ω, t⟫_ℝ) 1))) :
    ConvergesInLaw P l hX hY := by
  refine probabilityMeasure_tendsto_of_dense_charFun hD (fun δ hδ ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨K, hK, hKY, hKX⟩ := hTight δ hδ
    refine ⟨K, hK, ?_, ?_⟩
    · rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hY hK.isClosed.measurableSet.compl]
      exact hKY
    · filter_upwards [hKX] with i hi
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hX i) hK.isClosed.measurableSet.compl]
      exact hi
  · have hmap (Z : Ω → H) (hZ : Measurable Z) : charFun (P.map hZ.aemeasurable : Measure H) t =
        testedCharacteristic (P : Measure Ω) (fun ω ↦ ⟪Z ω, t⟫_ℝ) 1 := by
      rw [ProbabilityMeasure.toMeasure_map, charFun_eq_integral_innerProbChar,
        integral_map hZ.aemeasurable (innerProbChar t).continuous.aestronglyMeasurable]
      simp only [innerProbChar_apply, testedCharacteristic, one_mul]
    simp_rw [hmap (Y) hY, hmap _ (hX _)]
    exact hChar t ht

end PAM4D
