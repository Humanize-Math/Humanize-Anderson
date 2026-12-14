import FixedMass.QuadraticTightnessTerminalProjection
import FixedMass.EffectiveSymmetry

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 1024 in
/-- In the low-frequency pairing, the quadratic term after screen removal
has bound `4 ‖S V S‖² ‖z‖² / m`, where `S z = G q`. -/
theorem norm_terminal_low_test_remainder_le {α m τ : ℝ} (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2)
    (hm : 0 < m) (hτ : 0 < τ) (hmτ : τ * m ≤ 1) {U : UnitTorusOperator}
    (hU : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hSmall : let S := terminalSmoothing α τ hα hτ
      ‖S * effectivePotential (cutoffGreen m τ hm hτ) U * S‖ ≤ m / 4)
    (q z : UnitTorusL2) (hz : terminalSmoothing α τ hα hτ z = bareGreen m hm q) :
    let V := effectivePotential (cutoffGreen m τ hm hτ) U
    let S := terminalSmoothing α τ hα hτ
    let G := bareGreen m hm
    ‖⟪q, (terminalRealInverse m τ hm hτ U - G) q⟫_ℂ - ⟪G q, V (G q)⟫_ℂ‖ ≤
      4 / m * ‖S * V * S‖ ^ 2 * ‖z‖ ^ 2 := by
  dsimp only
  unfold terminalRealInverse
  exact @norm_low_test_remainder_of_factorization m τ hm hτ
    (unScreenedInverse (screenedInverse m τ hm hτ U) (correctionRoot m τ hm hτ))
    (bareGreen m hm) (effectivePotential (cutoffGreen m τ hm hτ) U)
    (terminalSmoothing α τ hα hτ) (terminalCompensated α m τ hα hαmax hm hτ)
    (Ring.inverse (1 - correctionRoot m τ hm hτ * screenedInverse m τ hm hτ U *
      correctionRoot m τ hm hτ))
    (cutoffGreen m τ hm hτ) (correctionRoot m τ hm hτ)
    (terminalSmoothing α τ hα hτ * effectivePotential (cutoffGreen m τ hm hτ) U *
      terminalSmoothing α τ hα hτ)
    q z (terminalSmoothing_mul_compensated hα hαmax hm hτ).1
    (terminalSmoothing_mul_compensated hα hαmax hm hτ).2
    (@terminal_unScreenedInverse_expansion α m τ hα hαmax hm hτ hmτ U hU hSmall)
    (bareGreen_inner_symmetric m hm) (terminalSmoothing_inner_symmetric hα hτ)
    (terminalCompensated_norm_le hα hαmax hm hτ)
    (terminal_screen_inverse_factor hα hαmax hm hτ hmτ hU hSmall).2 rfl hz


/-- Changing a quadratic source for a bounded operator has linear cost in
the norm of the omitted source. -/
theorem norm_quadratic_sub_le_source (A : UnitTorusOperator) (f q : UnitTorusL2) :
    ‖⟪f, A f⟫_ℂ - ⟪q, A q⟫_ℂ‖ ≤ ‖A‖ * ‖f - q‖ * (‖f‖ + ‖q‖) := by
  have h : ⟪f, A f⟫_ℂ - ⟪q, A q⟫_ℂ = ⟪f - q, A f⟫_ℂ + ⟪q, A (f - q)⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    abel
  rw [h]
  calc
    _ ≤ ‖f - q‖ * ‖A f‖ + ‖q‖ * ‖A (f - q)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ ‖f - q‖ * (‖A‖ * ‖f‖) + ‖q‖ * (‖A‖ * ‖f - q‖) := by
      gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

/-- One full source for the inverse difference, compared to the projected
effective-potential source. The error is a Sobolev tail plus the terminal
quadratic remainder in the smoothed potential. -/
theorem norm_terminal_test_sub_low_effective_le {α m τ D : ℝ} (hα : 0 ≤ α) (hαmax : α ≤ 1 / 2)
    (hm : 0 < m) (hτ : 0 < τ) (hmτ : τ * m ≤ 1) (hD : 0 ≤ D)
    {U : UnitTorusOperator} (hU : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hSmall : let S := terminalSmoothing α τ hα hτ
      ‖S * effectivePotential (cutoffGreen m τ hm hτ) U * S‖ ≤ m / 4)
    (hR : ‖screenedInverse m τ hm hτ U‖ ≤ D * τ)
    (f : UnitTorusL2) :
    let V := effectivePotential (cutoffGreen m τ hm hτ) U
    let S := terminalSmoothing α τ hα hτ
    let G := bareGreen m hm
    let q := terminalLowProjection τ f
    ‖⟪f, (terminalRealInverse m τ hm hτ U - G) f⟫_ℂ - ⟪G q, V (G q)⟫_ℂ‖ ≤
      2 * (D / m + 4 * D ^ 2 / m + m⁻¹) * ‖f‖ * ‖f - q‖ +
        4 / m * (Real.exp α / m) ^ 2 * ‖f‖ ^ 2 * ‖S * V * S‖ ^ 2 := by
  let V := effectivePotential (cutoffGreen m τ hm hτ) U
  let S := terminalSmoothing α τ hα hτ
  let G := bareGreen m hm
  let R := terminalRealInverse m τ hm hτ U
  let q := terminalLowProjection τ f
  let z := terminalLowGreen α m τ hα hm f
  let B := D / m + 4 * D ^ 2 / m + m⁻¹
  have hB : ‖R - G‖ ≤ B := by
    have hτ' : τ ≤ 1 / m := (le_div_iff₀ hm).mpr hmτ
    have hRb : ‖R‖ ≤ D * τ + 4 * D ^ 2 / m :=
      terminal_unScreenedInverse_norm_le hα hαmax hm hτ hmτ hU hSmall hD hR
    have hRD : D * τ ≤ D / m := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left hτ' hD
    have hG := bareGreen_norm_le m hm
    exact (norm_sub_le R G).trans (add_le_add (hRb.trans (add_le_add_right hRD _)) hG)
  have hq : ‖q‖ ≤ ‖f‖ := calc
    _ ≤ ‖terminalLowProjection τ‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f‖ :=
      mul_le_mul_of_nonneg_right (terminalLowProjection_norm_le τ) (norm_nonneg f)
    _ = _ := one_mul _
  have hz : ‖z‖ ≤ (Real.exp α / m) * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (terminalLowGreen_norm_le (τ := τ) hα hm) (norm_nonneg f))
  have hSplit : ‖⟪f, (R - G) f⟫_ℂ - ⟪G q, V (G q)⟫_ℂ‖ ≤
      ‖⟪f, (R - G) f⟫_ℂ - ⟪q, (R - G) q⟫_ℂ‖ +
        ‖⟪q, (R - G) q⟫_ℂ - ⟪G q, V (G q)⟫_ℂ‖ := by
    rw [show ⟪f, (R - G) f⟫_ℂ - ⟪G q, V (G q)⟫_ℂ =
      (⟪f, (R - G) f⟫_ℂ - ⟪q, (R - G) q⟫_ℂ) +
        (⟪q, (R - G) q⟫_ℂ - ⟪G q, V (G q)⟫_ℂ) by abel]
    exact norm_add_le _ _
  have hTail : ‖⟪f, (R - G) f⟫_ℂ - ⟪q, (R - G) q⟫_ℂ‖ ≤
      2 * B * ‖f‖ * ‖f - q‖ := by
    refine (norm_quadratic_sub_le_source _ _ _).trans ?_
    calc
      _ ≤ B * ‖f - q‖ * (‖f‖ + ‖f‖) := by gcongr
      _ = _ := by ring
  have hRemainder : ‖⟪q, (R - G) q⟫_ℂ - ⟪G q, V (G q)⟫_ℂ‖ ≤
      4 / m * (Real.exp α / m) ^ 2 * ‖f‖ ^ 2 * ‖S * V * S‖ ^ 2 := by
    refine (norm_terminal_low_test_remainder_le hα hαmax hm hτ hmτ hU hSmall q z
      (terminalSmoothing_terminalLowGreen hα hm hτ f)).trans ?_
    calc
      _ ≤ 4 / m * ‖S * V * S‖ ^ 2 * ((Real.exp α / m) * ‖f‖) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by positivity)
      _ = _ := by ring
  exact hSplit.trans (add_le_add hTail hRemainder)

/-- On units the effective-potential map is continuous. Its prescribed
ring-inverse version is zero on the complement, so it is Borel globally. -/
theorem measurable_effectivePotential_of_operator (K : UnitTorusOperator) :
    Measurable (effectivePotential K : UnitTorusOperator → UnitTorusOperator) := by
  classical
  let F (U : UnitTorusOperator) := 1 - U * K
  let good : Set UnitTorusOperator := {U | IsUnit (F U)}
  have hF : Continuous F := continuous_const.sub (continuous_id.mul continuous_const)
  have hGood : IsOpen good := (Units.isOpen (R := UnitTorusOperator)).preimage hF
  have hInv : ContinuousOn (fun U : UnitTorusOperator ↦ Ring.inverse (F U)) good := by
    intro U hU
    obtain ⟨u, hu⟩ : IsUnit (F U) := hU
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact (h.comp hF.continuousAt).continuousWithinAt
  have hCont : ContinuousOn (effectivePotential K) good := hInv.mul continuous_id.continuousOn
  have hPiece := hCont.measurable_piecewise (g := fun _ ↦ 0) continuousOn_const hGood.measurableSet
  have hEq : good.piecewise (effectivePotential K) (fun _ ↦ 0) = effectivePotential K := by
    funext U
    by_cases h : U ∈ good
    · exact piecewise_eq_of_mem good _ _ h
    · rw [piecewise_eq_of_not_mem good _ _ h, effectivePotential, Ring.inverse_non_unit _ h, zero_mul]
  rwa [hEq] at hPiece

section FiniteTests

variable {Ω ι J : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {l : Filter ι} {m : ℝ} {hm : 0 < m}
variable (data : TerminalOperatorInput P l m hm) (g : ι → ℝ)
variable (s : Finset J) (f : J → UnitTorusL2) (offset : ι → Ω → ℝ)

/-- The first-order effective-potential observation with the same free
centering and noise direction as the modified observation. -/
def TerminalOperatorInput.effectiveObservation (i : ι) (ω : Ω) : ℝ :=
  let V := effectivePotential (cutoffGreen m (data.τ i) hm (data.τ_pos i)) (data.U i ω)
  let G := bareGreen m hm
  let q := fun j ↦ terminalLowProjection (data.τ i) (f j)
  (g i)⁻¹ * (terminalTrace s q (G * V * G) + terminalTrace s f G).re + offset i ω

theorem TerminalOperatorInput.measurable_effectiveObservation
    (hOffset : ∀ i, Measurable (offset i)) (i : ι) :
    Measurable (data.effectiveObservation g s f offset i) := by
  let K := cutoffGreen m (data.τ i) hm (data.τ_pos i)
  let G := bareGreen m hm
  let q := fun j ↦ terminalLowProjection (data.τ i) (f j)
  have hTrace : Measurable (fun ω ↦ terminalTrace s q (G * effectivePotential K (data.U i ω) * G)) :=
    Finset.measurable_sum s fun j _ ↦
      (innerSL ℂ (q j)).measurable.comp (G.measurable.comp
        (measurable_effectivePotential_total_apply (data.U i) (data.U_bound_nonneg i)
          (data.norm_U_le i) (data.measurable_U i) m (data.τ i) hm (data.τ_pos i) (G (q j))))
  exact (measurable_const.mul (Complex.continuous_re.measurable.comp
    (hTrace.add measurable_const))).add (hOffset i)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 1024 in
/-- Quantitative comparison with the actual first-order effective
potential from the same terminal perturbation. -/
theorem TerminalOperatorInput.abs_realObservation_sub_effectiveObservation_le
    (i : ι) (ω : Ω) (hω : ω ∈ data.good i) (hgi : 0 < g i) (hτm : data.τ i * m ≤ 1)
    {a : ℝ}
    (hEstimate :
      let K := cutoffGreen m (data.τ i) hm (data.τ_pos i)
      let S := terminalSmoothing data.α (data.τ i) data.α_nonneg (data.τ_pos i)
      IsUnit (1 - data.U i ω * K) ∧ ‖S * effectivePotential K (data.U i ω) * S‖ ≤ m / 4 ∧
        ‖screenedInverse m (data.τ i) hm (data.τ_pos i) (data.U i ω)‖ ≤ data.D * data.τ i ∧
        ‖S * effectivePotential K (data.U i ω) * S‖ ≤ a) :
    |data.realObservation g s f offset i ω - data.effectiveObservation g s f offset i ω| ≤
      2 * (data.D / m + 4 * data.D ^ 2 / m + m⁻¹) *
          ((g i)⁻¹ * ∑ j ∈ s, ‖f j‖ * ‖f j - terminalLowProjection (data.τ i) (f j)‖) +
        4 / m * (Real.exp data.α / m) ^ 2 *
          ((g i)⁻¹ * a ^ 2) * ∑ j ∈ s, ‖f j‖ ^ 2 := by
  classical
  let U := data.U i ω
  let τ := data.τ i
  let K := cutoffGreen m τ hm (data.τ_pos i)
  let V := effectivePotential K U
  let G := bareGreen m hm
  let R := terminalRealInverse m τ hm (data.τ_pos i) U
  let q := fun j ↦ terminalLowProjection τ (f j)
  let B := data.D / m + 4 * data.D ^ 2 / m + m⁻¹
  let C := 4 / m * (Real.exp data.α / m) ^ 2
  obtain ⟨hU, hSmall, hR, hA⟩ := hEstimate
  have hPair (j : J) : ‖⟪f j, (R - G) (f j)⟫_ℂ - ⟪G (q j), V (G (q j))⟫_ℂ‖ ≤
      2 * B * ‖f j‖ * ‖f j - q j‖ + C * ‖f j‖ ^ 2 * a ^ 2 := by
    dsimp only [R, G, V, K, q, B, C, τ, U]
    refine le_trans (norm_terminal_test_sub_low_effective_le (U := data.U i ω) data.α_nonneg
      data.α_le hm (data.τ_pos i) hτm data.D_nonneg hU hSmall hR (f j)) ?_
    dsimp only
    exact add_le_add_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2) (by positivity)) _
  have hRω : terminalAuxiliaryInverse m τ hm (data.τ_pos i) (data.U i) (data.good i) ω = R :=
    piecewise_eq_of_mem (data.good i)
      (fun x ↦ terminalRealInverse m τ hm (data.τ_pos i) (data.U i x)) (fun _ ↦ 0) hω
  let c (j : J) := ⟪f j, (R - G) (f j)⟫_ℂ - ⟪G (q j), V (G (q j))⟫_ℂ
  have hTrace : terminalTrace s f R - (terminalTrace s q (G * V * G) + terminalTrace s f G) =
      ∑ j ∈ s, c j := by
    unfold terminalTrace
    rw [sub_add_eq_sub_sub_swap, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [c, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, inner_sub_right]
    rw [← bareGreen_inner_symmetric m hm (q j) (V (G (q j)))]
  have hg₀ := inv_nonneg.mpr hgi.le
  have hEq : data.realObservation g s f offset i ω - data.effectiveObservation g s f offset i ω =
      (g i)⁻¹ * (∑ j ∈ s, c j).re := by
    change (g i)⁻¹ * (terminalTrace s f
      (terminalAuxiliaryInverse m τ hm (data.τ_pos i) (data.U i) (data.good i) ω)).re +
      offset i ω - ((g i)⁻¹ * (terminalTrace s q (G * V * G) + terminalTrace s f G).re +
        offset i ω) = _
    rw [hRω, add_sub_add_right_eq_sub, ← mul_sub, ← Complex.sub_re, hTrace]
  rw [hEq, abs_mul, abs_of_nonneg hg₀]
  calc
    _ ≤ (g i)⁻¹ * ‖∑ j ∈ s, c j‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hg₀
    _ ≤ (g i)⁻¹ * ∑ j ∈ s, (2 * B * ‖f j‖ * ‖f j - q j‖ + C * ‖f j‖ ^ 2 * a ^ 2) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ ↦ hPair j)) hg₀
    _ = _ := by
      simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring

/-- Explicit deterministic error for the terminal pairing comparison. -/
def TerminalOperatorInput.terminalComparisonError (a : ι → ℝ) (i : ι) : ℝ :=
  2 * (data.D / m + 4 * data.D ^ 2 / m + m⁻¹) *
      ((g i)⁻¹ * ∑ j ∈ s, ‖f j‖ * ‖f j - terminalLowProjection (data.τ i) (f j)‖) +
    4 / m * (Real.exp data.α / m) ^ 2 * ((g i)⁻¹ * a i ^ 2) * ∑ j ∈ s, ‖f j‖ ^ 2

theorem TerminalOperatorInput.terminalComparisonError_tendsto {a : ι → ℝ}
    (hTail : Tendsto (fun i ↦
      (g i)⁻¹ * ∑ j ∈ s, ‖f j‖ * ‖f j - terminalLowProjection (data.τ i) (f j)‖) l (𝓝 0))
    (hSquare : Tendsto (fun i ↦ (g i)⁻¹ * a i ^ 2) l (𝓝 0)) :
    Tendsto (data.terminalComparisonError g s f a) l (𝓝 0) := by
  unfold TerminalOperatorInput.terminalComparisonError
  simpa only [zero_mul, mul_zero, add_zero] using
    (hTail.const_mul (2 * (data.D / m + 4 * data.D ^ 2 / m + m⁻¹))).add
      ((hSquare.const_mul (4 / m * (Real.exp data.α / m) ^ 2)).mul_const (∑ j ∈ s, ‖f j‖ ^ 2))

end FiniteTests

/-- Tested cumulants of the first-order effective observation and the
remaining nonreal screening comparison. -/
structure PhaseScreeningCumulantInput {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (l : Filter ι) (originalComplex modifiedComplex : ι → ℂ)
    (effective : ι → Ω → ℝ) (variance : ℝ) where
  screeningError : ι → ℝ
  screening : ∀ᶠ i in l, ‖originalComplex i - modifiedComplex i‖ ≤ screeningError i
  screening_rate : Tendsto screeningError l (𝓝 0)
  integrable_effective : ∀ i k, Integrable (fun ω ↦ effective i ω ^ k) P
  first : Tendsto (fun i ↦ realTestedCumulant P (effective i) 1) l (𝓝 0)
  second : Tendsto (fun i ↦ realTestedCumulant P (effective i) 2) l (𝓝 variance)
  higher : ∀ k ≥ 3, Tendsto (fun i ↦ realTestedCumulant P (effective i) k) l (𝓝 0)

/-- Convert explicit estimates for the physical terminal operator to phase
continuation. The pointwise terminal approximation and its rate are
consequences of the checked resolvent expansion. -/
def PhaseScreeningCumulantInput.toTerminalContinuation
    {Ω ι J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : Filter ι} {m : ℝ} {hm : 0 < m} {originalComplex : ι → ℂ} {v : ℝ}
    (data : TerminalOperatorInput P l m hm) (g : ι → ℝ)
    (hg : ∀ᶠ i in l, 0 < g i) (hg₀ : Tendsto g l (𝓝 0))
    (s : Finset J) (f : J → UnitTorusL2) (offset : ι → Ω → ℝ)
    (hOffset : ∀ i, Measurable (offset i))
    (a : ι → ℝ)
    (ha : ∀ᶠ i in l, ∀ ω ∈ data.good i,
      let K := cutoffGreen m (data.τ i) hm (data.τ_pos i)
      let S := terminalSmoothing data.α (data.τ i) data.α_nonneg (data.τ_pos i)
      ‖S * effectivePotential K (data.U i ω) * S‖ ≤ a i)
    (hSquare : Tendsto (fun i ↦ (g i)⁻¹ * a i ^ 2) l (𝓝 0))
    (hTail : Tendsto (fun i ↦
      (g i)⁻¹ * ∑ j ∈ s, ‖f j‖ * ‖f j - terminalLowProjection (data.τ i) (f j)‖) l (𝓝 0))
    (h : PhaseScreeningCumulantInput P l originalComplex (data.nonrealPhase g s f offset)
      (data.effectiveObservation g s f offset) v) :
    PhaseContinuationInput P l originalComplex v :=
  PhaseScreeningEffectiveInput.toTerminalContinuation data g hg hg₀ s f offset hOffset {
    screeningError := h.screeningError
    screening := h.screening
    screening_rate := h.screening_rate
    effective := data.effectiveObservation g s f offset
    terminalError := data.terminalComparisonError g s f a
    terminalGood := data.good
    measurable_terminalGood := data.measurable_good
    terminal := by
      filter_upwards [hg, data.τ_mass, data.estimates, ha] with i hgi hiMass hi hiA
      refine ⟨?_, fun ω hω ↦ ?_⟩
      · unfold TerminalOperatorInput.terminalComparisonError
        have hInv := inv_nonneg.mpr hgi.le
        have hD := data.D_nonneg
        positivity
      · obtain ⟨hU, hS, hR⟩ := hi ω hω
        exact data.abs_realObservation_sub_effectiveObservation_le g s f offset i ω hω hgi
          hiMass ⟨hU, hS, hR, hiA ω hω⟩
    terminal_rate := data.terminalComparisonError_tendsto g s f hTail hSquare
    terminal_bad_rate := data.bad_rate
    measurable_effective := data.measurable_effectiveObservation g s f offset hOffset
    integrable_effective := h.integrable_effective
    first := h.first
    second := h.second
    higher := h.higher }

/-- On the manuscript's terminal scale both deterministic error rates
follow from native smoothness and the roughness envelope. -/
def PhaseScreeningCumulantInput.toCanonicalTerminalContinuation
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℝ} {hm : 0 < m} {originalComplex : ℝ → ℂ} {v strength : ℝ}
    (data : TerminalOperatorInput P cutoffFilter m hm) (hstrength : 0 < strength)
    (s : Finset J) (f : J → UnitTorusL2) (offset : ℝ → Ω → ℝ)
    (hOffset : ∀ i, Measurable (offset i))
    (hNative : ∀ j, ∃ F : C(UnitTorus, ℂ), torusInitialDataL2 F = f j ∧
      ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)))
    (hTime : ∀ᶠ ε in cutoffFilter, data.τ ε = (finalRadius (logCutoff ε)) ^ 2)
    (A : ℝ) (k : ℕ)
    (hSmoothed : ∀ᶠ ε in cutoffFilter, ∀ ω ∈ data.good ε,
        let K := cutoffGreen m (data.τ ε) hm (data.τ_pos ε)
        let S := terminalSmoothing data.α (data.τ ε) data.α_nonneg (data.τ_pos ε)
        ‖S * effectivePotential K (data.U ε ω) * S‖ ≤
          A * (finalRadius (logCutoff ε))⁻¹ ^ 2 * roughThreshold strength (logCutoff ε) k)
    (h : PhaseScreeningCumulantInput P cutoffFilter originalComplex
      (data.nonrealPhase (coupling strength) s f offset)
      (data.effectiveObservation (coupling strength) s f offset) v) :
    PhaseContinuationInput P cutoffFilter originalComplex v := by
  have hg := coupling_eventually_pos_real_cutoff hstrength
  have hScale : Tendsto (fun ε ↦ (coupling strength ε)⁻¹ * data.τ ε ^ 5) cutoffFilter (𝓝 0) := by
    refine (tendsto_terminalTime_fifth_over_coupling strength).congr' ?_
    filter_upwards [hTime] with ε hε
    rw [hε]
  exact PhaseScreeningCumulantInput.toTerminalContinuation data (coupling strength) hg
    (coupling_tendsto_real_cutoff_zero strength) s f offset hOffset
    (fun ε ↦ A * (finalRadius (logCutoff ε))⁻¹ ^ 2 * roughThreshold strength (logCutoff ε) k)
    hSmoothed (tendsto_terminalRoughSquare_over_coupling hstrength A k)
    (tendsto_terminalLowProjection_finite_native data.τ (coupling strength) s f hNative 5
      (Eventually.of_forall data.τ_pos) hg hScale) h

/-- Terminal estimates on the actual cutoff scale, shared by every probe. -/
structure CanonicalTerminalRoughInput {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (m : ℝ) (hm : 0 < m) (strength : ℝ) where
  operator : TerminalOperatorInput P cutoffFilter m hm
  time : ∀ᶠ ε in cutoffFilter, operator.τ ε = (finalRadius (logCutoff ε)) ^ 2
  roughConstant : ℝ
  roughPower : ℕ
  smoothed_bound : ∀ᶠ ε in cutoffFilter, ∀ ω ∈ operator.good ε,
    let K := cutoffGreen m (operator.τ ε) hm (operator.τ_pos ε)
    let S := terminalSmoothing operator.α (operator.τ ε) operator.α_nonneg (operator.τ_pos ε)
    ‖S * effectivePotential K (operator.U ε ω) * S‖ ≤
      roughConstant * (finalRadius (logCutoff ε))⁻¹ ^ 2 * roughThreshold strength (logCutoff ε) roughPower

section CanonicalTerminalCumulants

variable {Ω : Type*} [MeasurableSpace Ω] {p : ProbabilityMeasure Ω}
variable {m strength : ℝ} (hm : 0 < m) (φ : UnitTorusMollifier)
variable (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (p : Measure Ω))
variable (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (p : Measure Ω))

theorem weightedTerminalTest_has_native_source {n : ℕ}
    (t : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∃ F : C(UnitTorus, ℂ), torusInitialDataL2 F =
      weightedTerminalTest (strength := strength) hm φ W W' hind t i ∧
      ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat)
        (fun x : Coordinates 4 ↦ F (torusProjection4 1 x)) := by
  obtain ⟨F, hSmooth, _, hF⟩ := unitTorusPhysicalProbe_native_test m hm i
  let c : ℂ := Real.sqrt (t i)
  refine ⟨c • F, ?_, ?_⟩
  · unfold torusInitialDataL2
    rw [map_smul]
    change c • torusInitialDataL2 F = c • (unitTorusPhysicalProbe m hm i).test
    rw [hF]
  · exact contDiff_const.smul hSmooth

def canonicalTerminalDiagonalCumulantInput
    (operator : TerminalOperatorInput (p : Measure Ω) cutoffFilter m hm)
    (C : ℝ → ℝ) (f : UnitTorusRapidCoefficientSpace) : Type _ :=
  let q := unitTorusRapidPhysicalProbe m hm f
  let F : Fin 1 → UnitTorusL2 := fun _ ↦ q.test
  let off := diagonalTerminalOffset (strength := strength) hm W f
  PhaseScreeningCumulantInput (p : Measure Ω) cutoffFilter
    (canonicalOriginalDiagonalComplexPhase p W φ m hm strength C f)
    (operator.nonrealPhase (coupling strength) Finset.univ F off)
    (operator.effectiveObservation (coupling strength) Finset.univ F off)
    (jointVariance (beta strength) 0 q.greenTest)

def canonicalTerminalMixedCumulantInput
    (operator : TerminalOperatorInput (p : Measure Ω) cutoffFilter m hm)
    (C : ℝ → ℝ) {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) : Type _ :=
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  let F := weightedTerminalTest (strength := strength) hm φ W W' hind t
  let off := mixedTerminalOffset (strength := strength) hm φ W W' hind t
  PhaseScreeningCumulantInput (p : Measure Ω) cutoffFilter
    (canonicalOriginalComplexPhase p W W' hind φ m hm strength C t)
    (operator.nonrealPhase (coupling strength) Finset.univ F off)
    (operator.effectiveObservation (coupling strength) Finset.univ F off)
    (jointVariance (beta strength) (M.noiseDirection t) (M.kernelDirection t))

/-- The canonical diagonal effective observable is the normalized first-order
Green pairing. The free resolvent terms cancel identically. -/
theorem canonicalTerminalDiagonal_effectiveObservation_eq
    (operator : TerminalOperatorInput (p : Measure Ω) cutoffFilter m hm)
    (f : UnitTorusRapidCoefficientSpace) (ε : ℝ) (ω : Ω) :
    let F : Fin 1 → UnitTorusL2 := fun _ ↦ (unitTorusRapidPhysicalProbe m hm f).test
    let off := diagonalTerminalOffset (strength := strength) hm W f
    let V := effectivePotential (cutoffGreen m (operator.τ ε) hm (operator.τ_pos ε)) (operator.U ε ω)
    let u := bareGreen m hm (terminalLowProjection (operator.τ ε) (F 0))
    operator.effectiveObservation (coupling strength) Finset.univ F off ε ω =
      W.evaluate 0 ω + (coupling strength ε)⁻¹ * (⟪u, V u⟫_ℂ).re := by
  dsimp only [TerminalOperatorInput.effectiveObservation, diagonalTerminalOffset,
    originalResolventCentering, terminalTrace, ContinuousLinearMap.mul_apply]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul, one_mul, Complex.add_re]
  rw [← bareGreen_inner_symmetric]
  ring

/-- In the canonical mixed observable, the deterministic free terms cancel
and leave the same original white noise and the weighted first-order
pairings of the projected Green tests. -/
theorem canonicalTerminalMixed_effectiveObservation_eq
    (operator : TerminalOperatorInput (p : Measure Ω) cutoffFilter m hm)
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (ht : ∀ i, 0 ≤ t i) (ε : ℝ) (ω : Ω) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    let F := weightedTerminalTest (strength := strength) hm φ W W' hind t
    let off := mixedTerminalOffset (strength := strength) hm φ W W' hind t
    let V := effectivePotential (cutoffGreen m (operator.τ ε) hm (operator.τ_pos ε)) (operator.U ε ω)
    let u (i : Fin n) := bareGreen m hm (terminalLowProjection (operator.τ ε) (M.probe i).test)
    operator.effectiveObservation (coupling strength) Finset.univ F off ε ω =
      W.evaluate (M.noiseDirection t) ω +
        (coupling strength ε)⁻¹ * ∑ i : Fin n, t i * (⟪u i, V (u i)⟫_ℂ).re := by
  let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
  let G := bareGreen m hm
  let F := weightedTerminalTest (strength := strength) hm φ W W' hind t
  let V := effectivePotential (cutoffGreen m (operator.τ ε) hm (operator.τ_pos ε)) (operator.U ε ω)
  let project := terminalLowProjection (operator.τ ε)
  let u (i : Fin n) := G (project (M.probe i).test)
  have hFree : (terminalTrace Finset.univ F G).re =
      ∑ i : Fin n, t i * (⟪(M.probe i).test, G (M.probe i).test⟫_ℂ).re := by
    rw [terminalTrace_weightedTerminalTest (strength := strength) hm φ W W' hind t ht G,
      Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, M]
  have hEffective : (terminalTrace (Finset.univ : Finset (Fin n)) (fun i ↦ project (F i))
      (G * V * G)).re = ∑ i : Fin n, t i * (⟪u i, V (u i)⟫_ℂ).re := by
    rw [terminalTrace, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ContinuousLinearMap.mul_apply, ← bareGreen_inner_symmetric m hm,
      F, weightedTerminalTest, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (ht i),
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, u, G, M]
  change (coupling strength ε)⁻¹ *
      (terminalTrace Finset.univ (fun i ↦ project (F i)) (G * V * G) + terminalTrace Finset.univ F G).re +
      (W.evaluate (M.noiseDirection t) ω +
        -(coupling strength ε)⁻¹ *
          ∑ i : Fin n, t i * (⟪(M.probe i).test, G (M.probe i).test⟫_ℂ).re) = _
  rw [Complex.add_re, hFree, hEffective]
  ring

/-- Physical comparison data for the chosen counterterm. All terminal
observations use the single indexed terminal perturbation. -/
def CanonicalTerminalCumulantInputs (C : ℝ → ℝ) : Type _ :=
  Σ data : CanonicalTerminalRoughInput (p : Measure Ω) m hm strength,
    (∀ f : UnitTorusRapidCoefficientSpace,
      canonicalTerminalDiagonalCumulantInput (strength := strength) hm φ W data.operator C f) ×
    (∀ (n : ℕ) (t : EuclideanSpace ℝ (Fin n)), (∀ j, 0 ≤ t j) →
      canonicalTerminalMixedCumulantInput (strength := strength) hm φ W W' hind data.operator C t)

def CanonicalTerminalCumulantInputs.toContinuation {C : ℝ → ℝ}
    (hstrength : 0 < strength)
    (h : CanonicalTerminalCumulantInputs (strength := strength) hm φ W W' hind C) :
    CanonicalPhaseContinuationInputs (strength := strength) hm φ W W' hind C := by
  letI : IsProbabilityMeasure (p : Measure Ω) := p.2
  let data := h.1
  refine ⟨?_, ?_⟩
  · intro f
    exact PhaseScreeningCumulantInput.toCanonicalTerminalContinuation (P := (p : Measure Ω))
      data.operator hstrength Finset.univ
      (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
      (diagonalTerminalOffset (strength := strength) hm W f)
      (fun _ ↦ (W.measurable_evaluate 0).add measurable_const)
      (fun _ ↦ ⟨unitTorusNativeRapidTest f, unitTorusNativeRapidTest_toL2 f,
        unitTorusNativeRapidTest_smooth f⟩)
      data.time data.roughConstant data.roughPower data.smoothed_bound (h.2.1 f)
  ·
    dsimp only
    intro n t ht
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    exact PhaseScreeningCumulantInput.toCanonicalTerminalContinuation (P := (p : Measure Ω))
      data.operator hstrength Finset.univ
      (weightedTerminalTest (strength := strength) hm φ W W' hind t)
      (mixedTerminalOffset (strength := strength) hm φ W W' hind t)
      (fun _ ↦ (W.measurable_evaluate (M.noiseDirection t)).add measurable_const)
      (weightedTerminalTest_has_native_source (strength := strength) hm φ W W' hind t)
      data.time data.roughConstant data.roughPower data.smoothed_bound (h.2.2 n t ht)

/-- The native strong-dual fluctuation conclusion after constructing both
physical boundaries, the terminal comparison, and the original inverse. -/
theorem canonical_counterterm_and_native_strong_law_of_terminal_cumulants
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (tuning : ℝ → ℝ → ℝ → TuningData)
    (hPhases : ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ γ > 0,
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) →
      ∀ C : ℝ → ℝ, (∀ ε ∈ Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) →
      CanonicalTerminalCumulantInputs (strength := strength) hm φ W W' hind C) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    letI : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
    letI : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩
    ∃ (ν γ : ℝ) (C : ℝ → ℝ), ν ∈ Ioo 0 1 ∧ 0 < γ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, (tuning ν γ ε).Tuned (C ε)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᵐ ω ∂(p : Measure Ω),
        IsDomainInverse (fixedMassOperator m strength ε (C ε) (M.mollifiedNoise ε ω))
          (M.realInverse C ε ω)) ∧
      PAM4D.ConvergesInLaw p cutoffFilter
        (fun ε ↦ continuous_unitTorusJointNativeStrongDistribution.measurable.comp
          (M.measurable_observed C ε))
        (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M.measurable_limit) :=
  canonical_counterterm_and_native_strong_law_of_phase_continuation hm φ W W' hind
    hstrength hcrit tuning (fun ν hν γ hγ hBudget C hC ↦
      (hPhases ν hν γ hγ hBudget C hC).toContinuation hm φ W W' hind hstrength)

/-- Only sufficiently small cutoffs enter the shooting and terminal
estimates. The inverse validity holds at every physical cutoff. -/
theorem canonical_counterterm_and_native_strong_law_of_eventual_tuning
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    (tuned : ℝ → ℝ → ℝ → ℝ → Prop)
    (hSelect : ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ γ > 0,
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) →
      ∀ᶠ ε in cutoffFilter, ∃ c, tuned ν γ ε c)
    (hInputs : ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ γ > 0,
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) →
      ∀ C : ℝ → ℝ, (∀ᶠ ε in cutoffFilter, tuned ν γ ε (C ε)) →
        CanonicalTerminalCumulantInputs (strength := strength) hm φ W W' hind C) :
    let M := unitTorusCanonicalLawData p m hm strength φ W W' hind
    letI : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
    letI : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩
    ∃ (ν γ : ℝ) (C : ℝ → ℝ), ν ∈ Ioo 0 1 ∧ 0 < γ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 2 * (1 - t) + γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4 * (1 - t) + γ < ldBudget strength ν t)) ∧
      (∀ᶠ ε in cutoffFilter, tuned ν γ ε (C ε)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᵐ ω ∂(p : Measure Ω),
        IsDomainInverse (fixedMassOperator m strength ε (C ε) (M.mollifiedNoise ε ω))
          (M.realInverse C ε ω)) ∧
      PAM4D.ConvergesInLaw p cutoffFilter
        (fun ε ↦ continuous_unitTorusJointNativeStrongDistribution.measurable.comp
          (M.measurable_observed C ε))
        (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M.measurable_limit) := by
  classical
  obtain ⟨ν,hν,γ,hγ,hBudget⟩ := exists_common_budget hstrength hcrit
  let C (ε : ℝ) := if h : ∃ c, tuned ν γ ε c then h.choose else 0
  have hC : ∀ᶠ ε in cutoffFilter, tuned ν γ ε (C ε) := by
    filter_upwards [hSelect ν hν γ hγ hBudget] with ε hε
    dsimp only [C]
    rw [dif_pos hε]
    exact hε.choose_spec
  refine ⟨ν,γ,C,hν,hγ,hBudget,hC,fun _ hε ↦ canonicalLawData_inverse hm φ W W' hind hstrength C hε,?_⟩
  exact canonicalNativeStrongLaw_tendsto_of_phase_continuation hm φ W W' hind hstrength hcrit C
    ((hInputs ν hν γ hγ hBudget C hC).toContinuation hm φ W W' hind hstrength)

end CanonicalTerminalCumulants

end
end FixedMass
