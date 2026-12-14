import PAM4D.HeatPathRegularity
import PAM4D.TaggedEntry
import PAM4D.TaggedProfileError

/-!
# Scalar comparison for the projected physical two-tag trajectories

The two connector integrals are continuous on positive heat times. On the
short logarithmic clock their image errors, the two mass perturbations and
the integrated backward mean defect give a uniform forcing bound.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

namespace PAM4D

theorem periodHeat4Real_time_continuousAt (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 0 < s)
    (z : Coordinates 4) : ContinuousAt (fun t ↦ periodHeat4Real L t z) s := by
  have h := Complex.continuous_re.continuousAt.comp
    (angledTorusHeat4_time_continuousAt L (u := 1) (by simp) (by simp) hs (torusProjection4 L z))
  have hEq {t : ℝ} (ht : 0 < t) : (angledTorusHeat4 L 1 t (torusProjection4 L z)).re = periodHeat4Real L t z := by
    rw [angledTorusHeat4_one L ht, Complex.ofReal_re, compactTorusHeat4_projection]
  have h' := h.tendsto
  change Tendsto (fun t ↦ (angledTorusHeat4 L 1 t (torusProjection4 L z)).re) (𝓝 s)
    (𝓝 ((angledTorusHeat4 L 1 s (torusProjection4 L z)).re)) at h'
  rw [hEq hs] at h'
  apply h'.congr'
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact hEq ht

theorem taggedHeatI_continuousAt (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 0 < s) :
    ContinuousAt (taggedHeatI L) s := by
  let a := s / 2
  let F (t : ℝ) := periodHeat4Real L (max a t) 0
  let G (t : ℝ) := ∫ v in (0 : ℝ)..t, F v
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t ↦
    (periodHeat4Real_time_continuousAt L (lt_of_lt_of_le (by dsimp [a]; positivity) (le_max_left a t)) 0).comp
      ((continuous_const.max continuous_id).continuousAt)
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
      (hF.stronglyMeasurableAtFilter volume (𝓝 t)) hF.continuousAt).continuousAt
  have hFormula (t : ℝ) (ht : a < t) : taggedHeatI L t = 2 * t * (G (t + t) - G t) := by
    have ht₀ : 0 ≤ t := le_of_lt (by dsimp [a] at ht; linarith)
    rw [taggedHeatI, intervalIntegral.integral_comp_add_right (f := fun v ↦ periodHeat4Real L v 0), zero_add]
    congr 1
    calc
      _ = ∫ v in t..t + t, F v := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le (le_add_of_nonneg_right ht₀)] at hv
        dsimp only [F]
        rw [max_eq_right (ht.le.trans hv.1)]
      _ = _ := by
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hF.intervalIntegrable (μ := volume) 0 t) (hF.intervalIntegrable t (t + t))
        exact eq_sub_of_add_eq' h
  have hc : Continuous (fun t ↦ 2 * t * (G (t + t) - G t)) := by fun_prop
  refine hc.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds (show a < s by dsimp [a]; linarith)] with t ht
  exact (hFormula t ht).symm

theorem taggedHeatJ_continuousAt (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 0 < s) :
    ContinuousAt (taggedHeatJ L) s :=
  ((continuous_const.mul (continuous_id.pow 2)).continuousAt).mul
    (periodHeat4Real_time_continuousAt L hs 0)

section Projection

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℂ A]

local instance (priority := 1001) : NormedSpace ℝ A := (‹NormedAlgebra ℝ A›).toNormedSpace

/-- The principal covariance field has the universal Euclidean loop constant.
This residual uses the actual torus loops and massive connectors. -/
def taggedPhysicalCovarianceResidual (L s : ℝ) (m : Fin 2 → ℂ) (a : Fin 2 → A)
    (b E : Fin 2 → Fin 2 → A) : Fin 2 → Fin 2 → A :=
  projectedTaggedCovariance (taggedHeatI L s) (taggedHeatJ L s)
    (fun i ↦ Complex.exp (-(m i) * (s : ℂ))) a b E - taggedField (2 * (16 * Real.pi ^ 2)⁻¹) b

theorem taggedPhysicalCovarianceResidual_continuous (L : ℝ) [Fact (0 < L)]
    {s : ℝ → ℝ} (hs : Continuous s) (hpos : ∀ t, 0 < s t) (m : Fin 2 → ℂ)
    {a : ℝ → Fin 2 → A} {b E : ℝ → Fin 2 → Fin 2 → A}
    (ha : Continuous a) (hb : Continuous b) (hE : Continuous E) :
    Continuous (fun t ↦ taggedPhysicalCovarianceResidual L (s t) m (a t) (b t) (E t)) := by
  letI : NormedSpace ℂ A := (‹NormedAlgebra ℂ A›).toNormedSpace
  have hI : Continuous (fun t ↦ taggedHeatI L (s t)) := continuous_iff_continuousAt.mpr fun t ↦
    (taggedHeatI_continuousAt L (hpos t)).comp hs.continuousAt
  have hJ : Continuous (fun t ↦ taggedHeatJ L (s t)) := continuous_iff_continuousAt.mpr fun t ↦
    (taggedHeatJ_continuousAt L (hpos t)).comp hs.continuousAt
  have ha' (i : Fin 2) : Continuous (fun t ↦ a t i) := (continuous_apply i).comp ha
  have hb' (i j : Fin 2) : Continuous (fun t ↦ b t i j) := (continuous_apply j).comp ((continuous_apply i).comp hb)
  have hE' (i j : Fin 2) : Continuous (fun t ↦ E t i j) := (continuous_apply j).comp ((continuous_apply i).comp hE)
  have hm (i : Fin 2) : Continuous (fun t ↦ Complex.exp (-(m i) * (s t : ℂ))) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hs)).cexp
  have hsplit (i j k : Fin 2) : Continuous (fun t ↦
      projectedSplit (taggedHeatI L (s t)) (taggedHeatJ L (s t)) (b t i i) (b t j k) (a t i)) := by
    unfold projectedSplit
    exact (((continuous_const.mul (hI.add hJ)).smul ((hb' i i).mul (hb' j k))).add
      ((continuous_const.mul hI).smul ((hb' j k).mul (hb' j k)))) |>.add
        (((ha' i).mul (hb' j k)).const_smul (4 : ℝ))
  apply continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hField : Continuous (fun t ↦ taggedField (2 * (16 * Real.pi ^ 2)⁻¹) (b t) i j) := by
    unfold taggedField
    exact ((((hb' i i).add (hb' j j)).mul (hb' i j)).add
      (((hb' i j).mul (hb' i j)).const_smul (2 : ℝ))).const_smul _
  change Continuous (fun t ↦ _ + _ + E t i j - taggedField (2 * (16 * Real.pi ^ 2)⁻¹) (b t) i j)
  exact ((((hm i).smul (hsplit i i j)).add ((hm j).smul (hsplit j i j))).add (hE' i j)).sub hField

variable [CompleteSpace A]

/-- The integrated short-clock covariance forcing from the backward mean,
the third-profile remainder, and the two physical heat loop errors. -/
theorem taggedPhysicalCovarianceResidual_integral {R D Cζ Dζ : ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hCζ : 0 ≤ Cζ) (hDζ : 0 ≤ Dζ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {L ε h B T : ℝ}, 1 ≤ L → 0 < ε → 0 ≤ h → 0 ≤ B → 0 ≤ T →
      ε ^ 2 * Real.exp (2 * T) ≤ 1 / 2 →
      ∀ (m : Fin 2 → ℂ), (∀ i, 0 ≤ (m i).re) → (∀ i, ‖m i‖ ≤ B) →
      ∀ (a ζ f : ℝ → Fin 2 → A) (b E : ℝ → Fin 2 → Fin 2 → A),
        Continuous a → Continuous b → Continuous E → Continuous ζ → (∀ i, Continuous fun t ↦ f t i) →
        (∀ t ∈ Icc 0 T, ‖b t‖ ≤ R * h) →
        (∀ t ∈ Icc 0 T, ∀ i, a t i = -((16 * Real.pi ^ 2)⁻¹ • b t i i) + ζ t i) →
        (∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun v ↦ ζ v i) ((2 : ℝ) • ζ t i + f t i) t) →
        (∀ i, ‖ζ T i‖ ≤ Dζ * h) →
        (∀ t ∈ Icc 0 T, ∀ i, ‖f t i‖ ≤ Cζ * h * (Real.exp (-2 * t) +
          min 2 (B * (ε ^ 2 * Real.exp (2 * t))) +
          Real.exp (-((1 / 16) * L ^ 2 / (ε ^ 2 * Real.exp (2 * t)))) + h)) →
        (∫ t in (0 : ℝ)..T, ‖E t‖) ≤ D * (h ^ 2 * (1 + Real.log (2 + B)) + T * h ^ 3) →
        (∫ t in (0 : ℝ)..T,
          ‖taggedPhysicalCovarianceResidual L (ε ^ 2 * Real.exp (2 * t)) m (a t) (b t) (E t)‖) ≤
          K * (h ^ 2 * (1 + Real.log (2 + B)) + T * h ^ 3) := by
  obtain ⟨C, hC, hLoops⟩ := taggedHeatIJ_error
  let c : ℝ := (16 * Real.pi ^ 2)⁻¹
  let K := D + 8 * R * (Dζ + 11 * Cζ) + 96 * C * R ^ 2 + 16 * |c| * R ^ 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro L ε h B T hL hε hh hB hT hr m hm hmB a ζ f b E ha hb hE hζ hf hbnd hlocal hDeriv hterm hMean hEB
  letI : Fact (0 < L) := ⟨zero_lt_one.trans_le hL⟩
  let s (t : ℝ) := ε ^ 2 * Real.exp (2 * t)
  let p (t : ℝ) := Real.exp (-((1 / 16) * L ^ 2 / s t))
  let w (t : ℝ) := min 2 (B * s t)
  let Z (t : ℝ) := ‖ζ t 0‖ + ‖ζ t 1‖
  let Λ := 1 + Real.log (2 + B)
  let M := h ^ 2 * Λ + T * h ^ 3
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hs : Continuous s := by unfold s; fun_prop
  have hpos (t : ℝ) : 0 < s t := by dsimp [s]; positivity
  have hsle (t : ℝ) (ht : t ∈ Icc 0 T) : s t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) (sq_nonneg _)).trans hr
  have hp : Continuous p := by
    exact Real.continuous_exp.comp ((continuous_const.div hs fun t ↦ (hpos t).ne').neg)
  have hw : Continuous w := continuous_const.min (continuous_const.mul hs)
  have hZi (i : Fin 2) : Continuous (fun t ↦ ‖ζ t i‖) := ((continuous_apply i).comp hζ).norm
  have hZc : Continuous Z := (hZi 0).add (hZi 1)
  have hZ (t : ℝ) (i : Fin 2) : ‖ζ t i‖ ≤ Z t := by
    fin_cases i
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have hMeanI (i : Fin 2) := taggedMeanDefect_physicalIntegral
    (A := A) (ζ := fun t ↦ ζ t i) (f := fun t ↦ f t i) (c := 1 / 16)
    hε hT (by norm_num) hL hB hh hCζ (hr.trans (by norm_num)) (hf i)
    (fun t ht ↦ hDeriv t ht i) (hterm i) (fun t ht ↦ hMean t ht i)
  have hZbudget : (∫ t in (0 : ℝ)..T, Z t) ≤ h * ((Dζ + 11 * Cζ) * Λ + Cζ * T * h) := by
    change (∫ t in (0 : ℝ)..T, ‖ζ t 0‖ + ‖ζ t 1‖) ≤ _
    rw [intervalIntegral.integral_add ((hZi 0).intervalIntegrable _ _) ((hZi 1).intervalIntegrable _ _)]
    refine (add_le_add (hMeanI 0) (hMeanI 1)).trans ?_
    norm_num
    refine mul_le_mul_of_nonneg_left ?_ hh
    have hLog : 0 ≤ Real.log (2 + B) := Real.log_nonneg (by linarith)
    dsimp [Λ]
    nlinarith only [mul_nonneg hLog hDζ, mul_nonneg hLog hCζ, hCζ]
  have hωbudget : (∫ t in (0 : ℝ)..T, C * p t) ≤ 8 * C := by
    rw [intervalIntegral.integral_const_mul, mul_comm 8]
    apply mul_le_mul_of_nonneg_left _ hC
    exact (taggedHeatImage_logIntegral hε hT (c := 1 / 16) (by norm_num) hL (hr.trans (by norm_num))).trans_eq (by norm_num)
  have hwd := heatMass_logIntegral hB hT (hr.trans (by norm_num))
  have hM (t : ℝ) (i : Fin 2) : ‖Complex.exp (-(m i) * (s t : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa [Complex.mul_re, neg_mul] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hm i)) (hpos t).le
  have hMass (t : ℝ) (i : Fin 2) : ‖Complex.exp (-(m i) * (s t : ℂ)) - 1‖ ≤ w t :=
    (heatMass_perturbation (hm i) (hpos t).le).trans (min_le_min_left _ (mul_le_mul_of_nonneg_right (hmB i) (hpos t).le))
  have hJConstant : (8 * Real.pi ^ 2)⁻¹ = 2 * c := by dsimp [c]; field_simp [Real.pi_ne_zero]; ring
  have hpEq (t : ℝ) : p t = Real.exp (-L ^ 2 / (16 * s t)) := by dsimp [p]; congr 1; ring
  have hLoopI (t : ℝ) (ht : t ∈ Icc 0 T) : |taggedHeatI L (s t) - c| ≤ C * p t := by
    rw [hpEq]
    exact (hLoops hL (hpos t) (hsle t ht)).1
  have hLoopJ (t : ℝ) (ht : t ∈ Icc 0 T) : |taggedHeatJ L (s t) - 2 * c| ≤ C * p t := by
    rw [← hJConstant, hpEq]
    exact (hLoops hL (hpos t) (hsle t ht)).2
  have hir := (taggedPhysicalCovarianceResidual_continuous L hs hpos m ha hb hE).norm.intervalIntegrable (μ := volume) 0 T
  have hBudget := projectedCovariance_forcingBudget hT (mul_nonneg hR hh) hlocal hLoopI hLoopJ
    (fun t _ ↦ hM t) (fun t _ ↦ hMass t) hbnd (fun t _ ↦ hZ t) (fun _ _ ↦ le_rfl) hir
    (hE.norm.intervalIntegrable _ _) (hZc.intervalIntegrable _ _) ((continuous_const.mul hp).intervalIntegrable _ _)
    (hw.intervalIntegrable _ _) hEB hZbudget hωbudget hwd
  refine hBudget.trans ?_
  change D * M + (8 * (R * h)) * (h * ((Dζ + 11 * Cζ) * Λ + Cζ * T * h)) +
    (12 * (R * h) ^ 2) * (8 * C) + (8 * |c| * (R * h) ^ 2) * (2 * Real.log (2 + B)) ≤ K * M
  have hMh : h ^ 2 ≤ M := by
    calc
      h ^ 2 = h ^ 2 * 1 := (mul_one _).symm
      _ ≤ h ^ 2 * Λ := mul_le_mul_of_nonneg_left hΛ (sq_nonneg h)
      _ ≤ M := le_add_of_nonneg_right (by positivity)
  have hMlog : h ^ 2 * Real.log (2 + B) ≤ M := by
    refine (mul_le_mul_of_nonneg_left (show Real.log (2 + B) ≤ Λ by dsimp [Λ]; linarith) (sq_nonneg h)).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  have hMz : h ^ 2 * ((Dζ + 11 * Cζ) * Λ + Cζ * T * h) ≤ (Dζ + 11 * Cζ) * M := by
    dsimp only [M]
    have h := mul_nonneg (show 0 ≤ Dζ + 10 * Cζ by positivity) (show 0 ≤ T * h ^ 3 by positivity)
    nlinarith only [h]
  have hA := mul_le_mul_of_nonneg_left hMz (show 0 ≤ 8 * R by positivity)
  have hB := mul_le_mul_of_nonneg_left hMh (show 0 ≤ 96 * C * R ^ 2 by positivity)
  have hW := mul_le_mul_of_nonneg_left hMlog (show 0 ≤ 16 * |c| * R ^ 2 by positivity)
  dsimp only [K]
  nlinarith only [hA, hB, hW]

end Projection

end PAM4D
