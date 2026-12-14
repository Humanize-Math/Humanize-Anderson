import PAM4D.Tightness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Tightness from square-integrable finite-dimensional approximations
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

noncomputable section
namespace PAM4D

variable {Ω ι E : Type*} [MeasurableSpace Ω]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem measure_norm_gt_le_secondMoment (P : Measure Ω) {X : Ω → E} (hX : Measurable X)
    {r : ℝ} (hr : 0 < r) :
    P {ω | r < ‖X ω‖} ≤ (∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ 2) ∂P) / ENNReal.ofReal (r ^ 2) := by
  refine (measure_mono (show {ω | r < ‖X ω‖} ⊆ {ω | ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal (‖X ω‖ ^ 2)} from
    fun ω hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hω.le 2))).trans ?_
  exact meas_ge_le_lintegral_div (hX.norm.pow_const 2).ennreal_ofReal.aemeasurable
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne' ENNReal.ofReal_ne_top

/-- A family supported on a fixed finite-dimensional subspace is tight
under a common second moment bound. -/
theorem isTightMeasureSet_of_finiteDimensional_secondMoment (μ : ι → Measure Ω)
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] (X : ι → Ω → E)
    (hX : ∀ i, Measurable (X i)) (hMem : ∀ i ω, X i ω ∈ S)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hNorm : ∀ i, (∫⁻ ω, ENNReal.ofReal (‖X i ω‖ ^ 2) ∂μ i) ≤ B) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) := by
  apply IsTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have heTop : e ≠ ⊤ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)
  have heR : 0 < e.toReal := ENNReal.toReal_pos he.ne' heTop
  let R := Real.sqrt ((B.toReal + 1) / e.toReal)
  have hR : 0 < R := Real.sqrt_pos_of_pos (div_pos (by positivity) heR)
  have hSq : R ^ 2 * e.toReal = B.toReal + 1 := by
    rw [show R ^ 2 = (B.toReal + 1) / e.toReal from Real.sq_sqrt (by positivity), div_mul_cancel₀ _ heR.ne']
  have hDiv : B / ENNReal.ofReal (R ^ 2) ≤ e := by
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hR)).ne' ENNReal.ofReal_ne_top).2
    rw [← ENNReal.ofReal_toReal hB.ne, ← ENNReal.ofReal_toReal heTop,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm, hSq]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  let K := Subtype.val '' closedBall (0 : S) R
  have hK : IsCompact K := (isCompact_closedBall (0 : S) R).image continuous_subtype_val
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [Measure.map_apply (hX i) hK.isClosed.measurableSet.compl]
  have hBad : X i ⁻¹' Kᶜ ⊆ {ω | R < ‖X i ω‖} := by
    intro ω hω
    change R < ‖X i ω‖
    apply lt_of_not_ge
    intro h
    apply hω
    exact ⟨⟨X i ω, hMem i ω⟩, by simpa only [mem_closedBall, dist_zero_right, Submodule.norm_coe] using h, rfl⟩
  exact (measure_mono hBad).trans ((measure_norm_gt_le_secondMoment (μ i) (hX i) hR).trans
    ((ENNReal.div_le_div_right (hNorm i) _).trans (hDiv.trans (min_le_left _ _))))

variable [CompleteSpace E] [MeasurableSub₂ E]

/-- Uniform mean-square approximation by measurable finite-rank fields
proves tightness in the ambient complete space. -/
theorem isTightMeasureSet_of_finiteRank_meanSquare_approximation (μ : ι → Measure Ω)
    (S : ℕ → Submodule ℝ E) [∀ k, FiniteDimensional ℝ (S k)]
    (X : ι → Ω → E) (Y : ℕ → ι → Ω → E)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ k i, Measurable (Y k i))
    (hMem : ∀ k i ω, Y k i ω ∈ S k)
    (B : ℕ → ℝ≥0∞) (hB : ∀ k, B k < ⊤)
    (hYNorm : ∀ k i, (∫⁻ ω, ENNReal.ofReal (‖Y k i ω‖ ^ 2) ∂μ i) ≤ B k)
    (hNear : ∀ δ > 0, ∃ k, ∀ i, (∫⁻ ω, ENNReal.ofReal (‖X i ω - Y k i ω‖ ^ 2) ∂μ i) ≤ δ) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) := by
  apply isTightMeasureSet_of_uniform_coupled_approximation μ hX hY
  · intro k
    exact isTightMeasureSet_of_finiteDimensional_secondMoment μ (S k) (Y k) (hY k) (hMem k) (B k) (hB k) (hYNorm k)
  · intro r hr δ hδ
    have hr₂ : 0 < ENNReal.ofReal (r ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)
    obtain ⟨k, hk⟩ := hNear (δ * ENNReal.ofReal (r ^ 2)) (ENNReal.mul_pos hδ.ne' hr₂.ne')
    refine ⟨k, fun i ↦ ?_⟩
    simp only [dist_eq_norm]
    refine (measure_norm_gt_le_secondMoment (μ i) ((hX i).sub (hY k i)) hr).trans ?_
    exact (ENNReal.div_le_iff hr₂.ne' ENNReal.ofReal_ne_top).2 (hk i)

end PAM4D
