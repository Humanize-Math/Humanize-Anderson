import FixedMass.PhysicalHeatCumulant
import FixedMass.ScreeningRareSupport
import FixedMass.ScreenedInverse

/-! Actual truncated cell integrals of the smoothed ordinary kernel in
the §5.1 block decomposition. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private abbrev unitHaar : Measure UnitTorus := volume

local instance : IsProbabilityMeasure unitHaar := ⟨by
  change (volume : Measure UnitTorus) univ = 1
  rw [torusVolume4]
  norm_num⟩

/-- The square norm of the physical heat vector is the heat kernel on
the diagonal at twice its heat time. -/
theorem physicalHeatVector_norm_sq_eq {t : ℝ} (ht : 0 < t) (x : UnitTorus) :
    ‖physicalHeatVector ht x‖ ^ 2 = compactTorusHeat4 1 (t + t) (0 : UnitTorus) := by
  have hHeat := congrArg Complex.ofReal (compactTorusHeat4_semigroup 1 ht ht x x)
  rw [← integral_complex_ofReal, sub_self] at hHeat
  have hInner : ⟪physicalHeatVector ht x,physicalHeatVector ht x⟫_ℂ =
      (compactTorusHeat4 1 (t + t) (0 : UnitTorus) : ℂ) := by
    rw [L2.inner_def, ← hHeat]
    apply integral_congr_ae
    filter_upwards [eventuallyEq_physicalHeatVector ht x] with y hy
    rw [hy, RCLike.inner_apply, torusHeatKernel, Complex.ofReal_mul]
    change (compactTorusHeat4 1 t (x - y) : ℂ) *
      star (compactTorusHeat4 1 t (x - y) : ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal, show y - x = -(x - y) by abel,
      compactTorusHeat4_even]
  rw [inner_self_eq_norm_sq_to_K] at hInner
  exact Complex.ofReal_injective ((Complex.ofReal_pow _ 2).trans hInner)

theorem exists_physicalHeatVector_norm_le_inverse :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ} (ht : 0 < t), t ≤ 1 → ∀ x : UnitTorus,
      ‖physicalHeatVector ht x‖ ≤ C * t⁻¹ := by
  obtain ⟨K,hK,hHeat⟩ := periodHeat4Real_uniform
  refine ⟨Real.sqrt (2 * K),Real.sqrt_nonneg _,?_⟩
  intro t ht ht₁ x
  have hDouble : 0 < t + t := add_pos ht ht
  have hInv : (t + t)⁻¹ ≤ t⁻¹ := (inv_le_inv₀ hDouble ht).2 (by linarith)
  have h₁ : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht₁
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [physicalHeatVector_norm_sq_eq ht x, mul_pow, Real.sq_sqrt (by positivity)]
  have hBound : compactTorusHeat4 1 (t + t) (0 : UnitTorus) ≤
      K * ((t + t)⁻¹ ^ 2 + 1) := by
    rw [show (0 : UnitTorus) = torusProjection4 1 0 by ext i; simp [torusProjection4],
      compactTorusHeat4_projection]
    simpa only [inv_one, one_pow] using hHeat (L := 1) zero_lt_one hDouble (0 : Coordinates 4)
  refine hBound.trans ?_
  have hSum := add_le_add (pow_le_pow_left₀ (by positivity) hInv 2)
    (show 1 ≤ t⁻¹ ^ 2 by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h₁ 2)
  linarith [mul_le_mul_of_nonneg_left hSum hK]

/-- The literal effective potential has norm of order `r⁻²`
under the scaled potential bound and the screened spectral gap. -/
theorem effectivePotential_norm_le_of_scaled_gap {m r c M : ℝ} (hm : 0 < m)
    (hr : 0 < r) (hc : 0 < c) (hM : 0 ≤ M) (U : ScreeningPotentialSection Ω) (ω : Ω)
    (hSize : U.bound ≤ M / r ^ 2)
    (hGap : ∀ f : UnitTorusDomain, (c / r ^ 2) * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (⟪(f : UnitTorusL2), screenedOperator m (r ^ 2) hm (sq_pos_of_pos hr) (U.operator ω) f⟫_ℂ).re) :
    ‖effectivePotential (cutoffGreen m (r ^ 2) hm (sq_pos_of_pos hr)) (U.operator ω)‖ ≤
      (M + M ^ 2 / c) / r ^ 2 := by
  have hr₂ : 0 < r ^ 2 := sq_pos_of_pos hr
  have hc' : 0 < c / r ^ 2 := div_pos hc hr₂
  let U₀ := U.operator ω
  let K := cutoffGreen m (r ^ 2) hm hr₂
  let R := screenedInverse m (r ^ 2) hm hr₂ U₀
  have hInv : IsUnit (1 - U₀ * K) :=
    screenedFactor_isUnit_of_positive_gap hm hr₂ hc' U₀ (U.operator_inner_symmetric ω) hGap
  have hId : effectivePotential K U₀ = U₀ + U₀ * R * U₀ :=
    (screened_resolvent_algebra (Ring.mul_inverse_cancel _ hInv) (Ring.inverse_mul_cancel _ hInv)).2.2.2
  have hR : ‖R‖ ≤ (c / r ^ 2)⁻¹ :=
    (screenedInverse_of_positive_gap hm hr₂ hc' U₀ (U.operator_inner_symmetric ω) hGap).2
  have hU₀ : ‖U₀‖ ≤ M / r ^ 2 := (U.operator_norm_le ω).trans hSize
  rw [hId]
  calc
    _ ≤ ‖U₀‖ + ‖U₀‖ * ‖R‖ * ‖U₀‖ :=
      (norm_add_le _ _).trans (add_le_add_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) _)
    _ ≤ M / r ^ 2 + (M / r ^ 2) * (c / r ^ 2)⁻¹ * (M / r ^ 2) :=
      add_le_add hU₀ (mul_le_mul (mul_le_mul hU₀ hR (norm_nonneg _) (by positivity))
        hU₀ (norm_nonneg _) (by positivity))
    _ = _ := by
      field_simp [hr.ne', hc.ne']
      ring

def physicalKernelCellRegion (S : Set UnitTorus) (R : ℝ) : Set (UnitTorus × UnitTorus) :=
  {p | p.1 ∈ S ∧ p.2 ∈ Metric.closedBall p.1 R}

theorem measurableSet_physicalKernelCellRegion {S : Set UnitTorus} (hS : MeasurableSet S) (R : ℝ) :
    MeasurableSet (physicalKernelCellRegion S R) := by
  have hD : Continuous (fun p : UnitTorus × UnitTorus ↦ dist p.2 p.1) :=
    continuous_snd.dist continuous_fst
  exact (hS.preimage measurable_fst).inter (measurableSet_le hD.measurable measurable_const)

theorem volume_physicalKernelCellRegion {S : Set UnitTorus} (hS : MeasurableSet S)
    {R : ℝ} (hR : 0 ≤ R) :
    unitHaar.prod unitHaar (physicalKernelCellRegion S R) =
      unitHaar S * unitHaar (Metric.closedBall 0 R) := by
  classical
  rw [Measure.prod_apply (measurableSet_physicalKernelCellRegion hS R)]
  have hEq : (fun x ↦ unitHaar (Prod.mk x ⁻¹' physicalKernelCellRegion S R)) =
      S.indicator (fun _ ↦ unitHaar (Metric.closedBall 0 R)) := by
    funext x
    by_cases hx : x ∈ S
    · have hSection : Prod.mk x ⁻¹' physicalKernelCellRegion S R = Metric.closedBall x R := by
        ext y
        simp [physicalKernelCellRegion, hx]
      rw [hSection, indicator_of_mem hx, unitTorus_volume_closedBall x hR,
        unitTorus_volume_closedBall 0 hR]
    · have hSection : Prod.mk x ⁻¹' physicalKernelCellRegion S R = ∅ := by
        ext y
        simp [physicalKernelCellRegion, hx]
      rw [hSection, indicator_of_not_mem hx, measure_empty]
  rw [hEq, lintegral_indicator_const hS, mul_comm]

private theorem measureReal_restrict_physicalKernelCellRegion {S : Set UnitTorus}
    (hS : MeasurableSet S) {R : ℝ} (hR : 0 ≤ R) :
    ((unitHaar.prod unitHaar).restrict (physicalKernelCellRegion S R)).real univ =
      unitHaar.real S * unitHaar.real (Metric.closedBall 0 R) := by
  rw [Measure.real_def, Measure.restrict_apply_univ, volume_physicalKernelCellRegion hS hR,
    ENNReal.toReal_mul, Measure.real_def, Measure.real_def]

/-- Real pairing of the actual smoothed kernel restricted to a cell of
the first variable and a separation radius for the second variable. -/
def physicalKernelCellPairing {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (R : ℝ) (ω : Ω) : ℝ :=
  ∫ p in physicalKernelCellRegion S R, ψ p * (physicalHeatSmoothedKernel ht (V ω) p).re
    ∂unitHaar.prod unitHaar

private theorem measurable_kernelCell_integral {D : Type*} [MeasurableSpace D]
    (ρ : Measure D) [IsFiniteMeasure ρ] (F : D × Ω → ℝ) (hF : Measurable F) :
    Measurable (fun ω : Ω ↦ ∫ p, F (p,ω) ∂ρ) :=
  (hF.stronglyMeasurable.integral_prod_left' (μ := ρ)).measurable

set_option maxHeartbeats 200000 in
theorem measurable_physicalKernelCellPairing {t : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f))
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (R : ℝ) :
    Measurable (physicalKernelCellPairing ht V ψ S R) := by
  unfold physicalKernelCellPairing
  refine measurable_kernelCell_integral
    ((unitHaar.prod unitHaar).restrict (physicalKernelCellRegion S R))
    (fun p : (UnitTorus × UnitTorus) × Ω ↦ ψ p.1 *
      (physicalHeatSmoothedKernel ht (V p.2) p.1).re) ?_
  have hK0 : Measurable (fun z : (UnitTorus × UnitTorus) × Ω ↦
      physicalHeatSmoothedKernel ht (V z.2) z.1) := measurable_physicalHeatKernelField ht V hV
  have hRe : Measurable (fun z : (UnitTorus × UnitTorus) × Ω ↦
      (physicalHeatSmoothedKernel ht (V z.2) z.1).re) := Complex.continuous_re.measurable.comp hK0
  exact (ψ.continuous.measurable.comp
    (measurable_fst : Measurable (Prod.fst : (UnitTorus × UnitTorus) × Ω → _))).mul hRe

omit [MeasurableSpace Ω] in
theorem abs_physicalKernelCellPairing_le {t A M : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (V : Ω → UnitTorusOperator) (hV : ∀ ω, ‖V ω‖ ≤ M)
    (hHeat : ∀ x : UnitTorus, ‖physicalHeatVector ht x‖ ≤ A)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) {S : Set UnitTorus} (hS : MeasurableSet S)
    {R : ℝ} (hR : 0 ≤ R) (ω : Ω) :
    |physicalKernelCellPairing ht V ψ S R ω| ≤
      ‖ψ‖ * (A * M * A) * (unitHaar.real S * unitHaar.real (Metric.closedBall 0 R)) := by
  have hInner (p : UnitTorus × UnitTorus) :
      ‖physicalHeatSmoothedKernel ht (V ω) p‖ ≤ A * M * A := by
    let a := physicalHeatVector ht p.1
    let b := physicalHeatVector ht p.2
    change ‖⟪a,V ω b⟫_ℂ‖ ≤ _
    rw [mul_assoc]
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hHeat p.1) (((V ω).le_opNorm b).trans
      (mul_le_mul (hV ω) (hHeat p.2) (norm_nonneg _) hM)) (norm_nonneg _) hA
  have hPoint (p : UnitTorus × UnitTorus) :
      ‖ψ p * (physicalHeatSmoothedKernel ht (V ω) p).re‖ ≤ ‖ψ‖ * (A * M * A) := by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (ψ.norm_coe_le_norm _) ((Complex.abs_re_le_norm _).trans (hInner p))
      (abs_nonneg _) (norm_nonneg _)
  let ρ := (unitHaar.prod unitHaar).restrict (physicalKernelCellRegion S R)
  have h := norm_integral_le_of_norm_le_const (μ := ρ) (ae_of_all ρ hPoint)
  change |physicalKernelCellPairing ht V ψ S R ω| ≤ _ at h
  simpa only [ρ, measureReal_restrict_physicalKernelCellRegion hS hR] using h

omit [MeasurableSpace Ω] in
/-- Local comparisons of smoothed kernels carry directly to the
truncated cell integrals, with their geometric volume factor. -/
theorem abs_physicalKernelCellPairing_sub_le_of_weight {t d w : ℝ} (ht : 0 < t)
    {Ξ : Type*} (V : Ω → UnitTorusOperator) (W : Ξ → UnitTorusOperator)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) {S : Set UnitTorus} (hS : MeasurableSet S)
    {R : ℝ} (hR : 0 ≤ R) (ω : Ω) (η : Ξ)
    (hw : 0 ≤ w) (hWeight : ∀ p : UnitTorus × UnitTorus, p.1 ∈ S → ‖ψ p‖ ≤ w)
    (hLocal : ∀ p ∈ physicalKernelCellRegion S R,
      ‖physicalHeatSmoothedKernel ht (V ω) p - physicalHeatSmoothedKernel ht (W η) p‖ ≤ d) :
    |physicalKernelCellPairing ht V ψ S R ω - physicalKernelCellPairing ht W ψ S R η| ≤
      w * d * (unitHaar.real S * unitHaar.real (Metric.closedBall 0 R)) := by
  let D := physicalKernelCellRegion S R
  let ρ := (unitHaar.prod unitHaar).restrict D
  let f (z : UnitTorus × UnitTorus) := ψ z * (physicalHeatSmoothedKernel ht (V ω) z).re
  let g (z : UnitTorus × UnitTorus) := ψ z * (physicalHeatSmoothedKernel ht (W η) z).re
  have hf : Integrable f ρ := (ψ.continuous.mul
    (Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht (V ω)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g ρ := (ψ.continuous.mul
    (Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht (W η)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hD : MeasurableSet D := measurableSet_physicalKernelCellRegion hS R
  have hPoint : ∀ᵐ p ∂ρ, ‖f p - g p‖ ≤ w * d := by
    filter_upwards [ae_restrict_mem hD] with p hp
    simp only [f, g, ← mul_sub, ← Complex.sub_re, norm_mul]
    exact mul_le_mul (hWeight p hp.1)
      ((Complex.abs_re_le_norm _).trans (hLocal p hp)) (norm_nonneg _) hw
  have hNorm := norm_integral_le_of_norm_le_const hPoint
  change |(∫ p, f p ∂ρ) - ∫ p, g p ∂ρ| ≤ _
  rw [← integral_sub hf hg]
  simpa only [Real.norm_eq_abs, ρ, D, measureReal_restrict_physicalKernelCellRegion hS hR,
    Pi.sub_apply] using hNorm

omit [MeasurableSpace Ω] in
theorem abs_physicalKernelCellPairing_sub_le {t d : ℝ} (ht : 0 < t)
    {Ξ : Type*} (V : Ω → UnitTorusOperator) (W : Ξ → UnitTorusOperator)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) {S : Set UnitTorus} (hS : MeasurableSet S)
    {R : ℝ} (hR : 0 ≤ R) (ω : Ω) (η : Ξ)
    (hLocal : ∀ p ∈ physicalKernelCellRegion S R,
      ‖physicalHeatSmoothedKernel ht (V ω) p - physicalHeatSmoothedKernel ht (W η) p‖ ≤ d) :
    |physicalKernelCellPairing ht V ψ S R ω - physicalKernelCellPairing ht W ψ S R η| ≤
      ‖ψ‖ * d * (unitHaar.real S * unitHaar.real (Metric.closedBall 0 R)) :=
  abs_physicalKernelCellPairing_sub_le_of_weight ht V W ψ hS hR ω η
    (norm_nonneg _) (fun p _ ↦ ψ.norm_coe_le_norm p) hLocal

omit [MeasurableSpace Ω] in
theorem abs_physicalKernelCellPairing_le_of_kernel_bound {t d w : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (ψ : C(UnitTorus × UnitTorus, ℝ))
    {S : Set UnitTorus} (hS : MeasurableSet S) {R : ℝ} (hR : 0 ≤ R) (ω : Ω)
    (hw : 0 ≤ w) (hWeight : ∀ p : UnitTorus × UnitTorus, p.1 ∈ S → ‖ψ p‖ ≤ w)
    (hK : ∀ p ∈ physicalKernelCellRegion S R, ‖physicalHeatSmoothedKernel ht (V ω) p‖ ≤ d) :
    |physicalKernelCellPairing ht V ψ S R ω| ≤
      w * d * (unitHaar.real S * unitHaar.real (Metric.closedBall 0 R)) := by
  have hZero (p : UnitTorus × UnitTorus) : physicalHeatSmoothedKernel ht 0 p = 0 := by
    simp [physicalHeatSmoothedKernel]
  have hZero₀ : physicalKernelCellPairing ht (fun _ : Unit ↦ 0) ψ S R () = 0 := by
    simp only [physicalKernelCellPairing,hZero,Complex.zero_re,mul_zero,integral_zero]
  have h := abs_physicalKernelCellPairing_sub_le_of_weight ht V (fun _ : Unit ↦ 0) ψ hS hR ω ()
    hw hWeight (fun p hp ↦ by simpa only [hZero,sub_zero] using hK p hp)
  simpa only [hZero₀,sub_zero] using h

theorem unitTorus_measureReal_closedBall_le (x : UnitTorus) {R : ℝ} (hR : 0 ≤ R) :
    unitHaar.real (Metric.closedBall x R) ≤ (2 * R) ^ 4 := by
  rw [Measure.real_def, unitTorus_volume_closedBall x hR, ENNReal.toReal_ofReal (by positivity)]
  exact pow_le_pow_left₀ (le_min zero_le_one (by positivity)) (min_le_right _ _) _

omit [MeasurableSpace Ω] in
/-- At heat time `α*r²`, the truncated integral over a cell of side
`r` is bounded by a constant times `r²` times the fourth power of the
dimensionless separation cutoff. -/
theorem exists_abs_physicalKernelCellPairing_radius_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α r b M : ℝ} (hα : 0 < α) (hr : 0 < r)
      (_hTime : α * r ^ 2 ≤ 1) (_hb : 0 ≤ b) (_hM : 0 ≤ M)
      (V : Ω → UnitTorusOperator), (∀ ω, ‖V ω‖ ≤ M / r ^ 2) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (z : UnitTorus) (ω : Ω),
        |physicalKernelCellPairing (mul_pos hα (sq_pos_of_pos hr)) V ψ
          (Metric.closedBall z (r / 2)) (b * r) ω| ≤
          ‖ψ‖ * (C * M / α ^ 2) * (2 * b) ^ 4 * r ^ 2 := by
  obtain ⟨A,hA,hHeat⟩ := exists_physicalHeatVector_norm_le_inverse
  refine ⟨A ^ 2,sq_nonneg _,?_⟩
  intro α r b M hα hr hTime hb hM V hV ψ z ω
  have hT : 0 < α * r ^ 2 := mul_pos hα (sq_pos_of_pos hr)
  have hCell : unitHaar.real (Metric.closedBall z (r / 2)) ≤ r ^ 4 := by
    have h := unitTorus_measureReal_closedBall_le z (show 0 ≤ r / 2 by positivity)
    simpa only [show 2 * (r / 2) = r by ring] using h
  have hSeparation := unitTorus_measureReal_closedBall_le (0 : UnitTorus) (show 0 ≤ b * r by positivity)
  refine (abs_physicalKernelCellPairing_le hT (by positivity) (div_nonneg hM (sq_nonneg r))
    V hV (hHeat hT hTime) ψ Metric.isClosed_closedBall.measurableSet (show 0 ≤ b * r by positivity) ω).trans ?_
  calc
    _ ≤ ‖ψ‖ * ((A * (α * r ^ 2)⁻¹) * (M / r ^ 2) * (A * (α * r ^ 2)⁻¹)) *
        (r ^ 4 * (2 * (b * r)) ^ 4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hCell hSeparation measureReal_nonneg (by positivity)) (by positivity)
    _ = _ := by
      field_simp [hα.ne', hr.ne']
      ring

end FixedMass
