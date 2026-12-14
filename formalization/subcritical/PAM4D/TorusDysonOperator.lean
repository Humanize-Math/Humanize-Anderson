import PAM4D.TorusHeatMultiplier
import PAM4D.BridgeDysonJoint

/-! Brownian-bridge Dyson kernels and their operators on the compact
physical Haar torus. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

set_option maxHeartbeats 600000

variable {L : ℝ} [Fact (0 < L)]

def compactTorusHeatTransition (L : ℝ) [Fact (0 < L)] (t : ℝ) (x y : PAMTorus L) : ℝ≥0∞ :=
  ENNReal.ofReal (compactTorusHeat4 L t (x - y))

theorem compactTorusHeatTransition_joint_measurable :
    Measurable (fun z : ℝ × PAMTorus L × PAMTorus L =>
      compactTorusHeatTransition L z.1 z.2.1 z.2.2) :=
  ((compactTorusHeat4_joint_measurable L).comp (measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))).ennreal_ofReal

theorem compactTorusHeatTransition_projection {t : ℝ} (ht : 0 < t) (x y : Coordinates 4) :
    compactTorusHeatTransition L t (torusProjection4 L x) (torusProjection4 L y) =
      periodicHeatTransition L t x y := by
  rw [compactTorusHeatTransition, ← torusProjection4_sub, compactTorusHeat4_projection]
  exact ENNReal.ofReal_toReal (periodicHeatTransition_lt_top (Fact.out : 0 < L) ht x y).ne

private theorem compactTorusHeatTransition_pos {t : ℝ} (ht : 0 < t) (x y : PAMTorus L) :
    0 < compactTorusHeatTransition L t x y := by
  obtain ⟨x, rfl⟩ : ∃ a : Coordinates 4, torusProjection4 L a = x :=
    ⟨_, torusProjection4_representative L x⟩
  obtain ⟨y, rfl⟩ : ∃ a : Coordinates 4, torusProjection4 L a = y :=
    ⟨_, torusProjection4_representative L y⟩
  rw [compactTorusHeatTransition_projection ht]
  exact periodicHeatTransition_pos ht x y

private theorem compactTorusHeatTransition_semigroup {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : PAMTorus L) :
    (∫⁻ z, compactTorusHeatTransition L s x z * compactTorusHeatTransition L t z y) =
      compactTorusHeatTransition L (s + t) x y := by
  let F (z : PAMTorus L) := compactTorusHeat4 L s (x - z) * compactTorusHeat4 L t (z - y)
  have hF : Measurable F :=
    ((compactTorusHeat4_measurable L s).comp (measurable_const.sub measurable_id)).mul
      ((compactTorusHeat4_measurable L t).comp (measurable_id.sub_const _))
  have hP (r : ℝ) (z : PAMTorus L) : 0 ≤ compactTorusHeat4 L r z :=
    periodHeat4Real_nonneg _ _ _
  obtain ⟨C,hC,hHeat⟩ := periodHeat4Real_uniform
  have hFI : Integrable F := by
    refine memLp_one_iff_integrable.mp (MemLp.of_bound hF.aestronglyMeasurable
      ((C * (s⁻¹ ^ 2 + L⁻¹ ^ 4)) * (C * (t⁻¹ ^ 2 + L⁻¹ ^ 4))) (.of_forall fun z => ?_))
    change ‖compactTorusHeat4 L s (x - z) * compactTorusHeat4 L t (z - y)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hP _ _) (hP _ _))]
    exact mul_le_mul (hHeat (Fact.out : 0 < L) hs _) (hHeat (Fact.out : 0 < L) ht _)
      (hP _ _) (by positivity)
  calc
    _ = ∫⁻ z, ENNReal.ofReal (F z) := lintegral_congr fun z =>
      (ENNReal.ofReal_mul (hP _ _)).symm
    _ = ENNReal.ofReal (∫ z, F z) :=
      (ofReal_integral_eq_lintegral_ofReal hFI (.of_forall fun _ => mul_nonneg (hP _ _) (hP _ _))).symm
    _ = _ := congrArg ENNReal.ofReal (compactTorusHeat4_semigroup L hs ht x y)

private theorem compactTorusHeatTransition_measurable (t : ℝ) :
    Measurable (Function.uncurry (compactTorusHeatTransition L t)) := by
  change Measurable (fun z : PAMTorus L × PAMTorus L => ENNReal.ofReal (compactTorusHeat4 L t (z.1 - z.2)))
  exact ((compactTorusHeat4_measurable L t).comp (measurable_fst.sub measurable_snd)).ennreal_ofReal

private theorem compactTorusHeatTransition_lt_top {t : ℝ} (_ht : 0 < t) (x y : PAMTorus L) :
    compactTorusHeatTransition L t x y < ∞ := ENNReal.ofReal_lt_top

private theorem compactTorus_finiteBridgeMeasure_probability (n : ℕ) (gaps : Fin (n + 1) → ℝ)
    (hGaps : ∀ j, 0 < gaps j) (x y : PAMTorus L) :
    IsProbabilityMeasure (finiteBridgeMeasure volume (compactTorusHeatTransition L) n gaps x y) := by
  constructor
  rw [finiteBridgeMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hSum := Finset.sum_pos (fun j _ => hGaps j) Finset.univ_nonempty
  exact finiteBridgeDensity_integral volume (compactTorusHeatTransition L)
    compactTorusHeatTransition_measurable compactTorusHeatTransition_semigroup n gaps hGaps x y
    (compactTorusHeatTransition_pos hSum x y) (compactTorusHeatTransition_lt_top hSum x y)

theorem compactTorus_bridgeDysonTerm_bound (U : PAMTorus L → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ x, ‖U x‖ ≤ M) (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : PAMTorus L) :
    ‖bridgeDysonTerm volume (compactTorusHeatTransition L) U n t x y‖ ≤
      (compactTorusHeatTransition L t x y).toReal * ((M * t) ^ n / (n.factorial : ℝ)) :=
  bridgeDysonTerm_bound volume (compactTorusHeatTransition L) compactTorusHeatTransition_measurable
    compactTorusHeatTransition_lt_top compactTorusHeatTransition_pos
    compactTorus_finiteBridgeMeasure_probability U hM hU n ht x y

def compactTorusDysonKernel (U : PAMTorus L → ℂ) (t : ℝ) (z : PAMTorus L × PAMTorus L) : ℂ :=
  bridgeDysonKernel volume (compactTorusHeatTransition L) U t z.1 z.2

theorem compactTorusDysonKernel_norm_bound (U : PAMTorus L → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ x, ‖U x‖ ≤ M) {t : ℝ} (ht : 0 < t) (z : PAMTorus L × PAMTorus L) :
    ‖compactTorusDysonKernel U t z‖ ≤ compactTorusHeat4 L t (z.1 - z.2) * Real.exp (M * t) := by
  have hHeat : (compactTorusHeatTransition L t z.1 z.2).toReal = compactTorusHeat4 L t (z.1 - z.2) :=
    ENNReal.toReal_ofReal (periodHeat4Real_nonneg _ _ _)
  simpa only [compactTorusDysonKernel, hHeat] using
    bridgeDysonKernel_norm_bound volume (compactTorusHeatTransition L) U M t z.1 z.2
      (fun n => compactTorus_bridgeDysonTerm_bound U hM hU n ht z.1 z.2)

theorem compactTorusDysonKernelPositive_joint_measurable {U : PAMTorus L → ℂ} (hU : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) :
    Measurable (fun z : ℝ × PAMTorus L × PAMTorus L =>
      if 0 < z.1 then compactTorusDysonKernel U z.1 z.2 else 0) := by
  apply bridgeDysonKernelPositive_joint_measurable volume (compactTorusHeatTransition L)
    compactTorusHeatTransition_joint_measurable U hU
  intro t ht x y
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => compactTorus_bridgeDysonTerm_bound U hM hUM n ht x y)
    ((Real.summable_pow_div_factorial (M*t)).mul_left _)

theorem compactTorusDysonKernel_duhamel {U : PAMTorus L → ℂ} (hU : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) {t : ℝ} (ht : 0 < t) (x y : PAMTorus L) :
    compactTorusDysonKernel U t (x,y) = torusHeatKernel L t (x,y) +
      ∫ s in Ioo (0 : ℝ) t, ∫ z,
        compactTorusHeat4 L (t - s) (x - z) • (U z * compactTorusDysonKernel U s (z, y)) := by
  have hHeat (s : ℝ) (x y : PAMTorus L) :
      (compactTorusHeatTransition L s x y).toReal = compactTorusHeat4 L s (x - y) :=
    ENNReal.toReal_ofReal (periodHeat4Real_nonneg _ _ _)
  simpa only [compactTorusDysonKernel, torusHeatKernel, hHeat, Complex.real_smul, mul_one] using
    bridgeDysonKernel_duhamel volume (compactTorusHeatTransition L) compactTorusHeatTransition_joint_measurable
      compactTorusHeatTransition_lt_top compactTorusHeatTransition_pos compactTorusHeatTransition_semigroup
      U hU hM hUM (fun n _ hs x y => compactTorus_bridgeDysonTerm_bound U hM hUM n hs x y) ht x y

theorem compactTorusDysonKernel_measurable {U : PAMTorus L → ℂ} (hU : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    Measurable (compactTorusDysonKernel U t) := by
  have hSlice : Measurable (fun z : PAMTorus L × PAMTorus L => (t,z)) :=
    measurable_const.prodMk measurable_id
  have h := (compactTorusDysonKernelPositive_joint_measurable hU hM hUM).comp hSlice
  simpa only [Function.comp_def, if_pos ht] using h

private theorem compactTorusDysonKernel_bounded (U : PAMTorus L → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ x, ‖U x‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖compactTorusDysonKernel U t z‖ ≤ B := by
  obtain ⟨C,hC,hHeat⟩ := periodHeat4Real_uniform
  refine ⟨(C * (t⁻¹ ^ 2 + L⁻¹ ^ 4)) * Real.exp (M*t), by positivity, fun z => ?_⟩
  refine (compactTorusDysonKernel_norm_bound U hM hU ht z).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  exact hHeat (Fact.out : 0 < L) ht _

/-- The literal Dyson integral defines an operator on Haar L². -/
def compactTorusDysonOperator {U : PAMTorus L → ℂ} (hU : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  boundedIntegralKernelOperator (compactTorusDysonKernel_measurable hU hM hUM ht)
    (compactTorusDysonKernel_bounded U hM hUM ht).choose_spec.1
    (compactTorusDysonKernel_bounded U hM hUM ht).choose_spec.2

theorem compactTorusDysonOperator_coe {U : PAMTorus L → ℂ} (hU : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) {t : ℝ} (ht : 0 < t)
    (f : PhysicalTorusL2 L) :
    (⇑(compactTorusDysonOperator hU hM hUM ht f)) =ᵐ[volume]
      boundedIntegralKernelFn volume (compactTorusDysonKernel U t) f :=
  boundedIntegralKernelOperator_coe _ _ _ _

/-- The sharp bounded-potential growth estimate transfers from the
literal kernel to its physical L² operator. -/
theorem compactTorusDysonOperator_norm_le {U : PAMTorus L → ℂ} (hU : Measurable U)
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    ‖compactTorusDysonOperator hU hM hUM ht‖ ≤ Real.exp (M*t) := by
  let P (z : PAMTorus L × PAMTorus L) := compactTorusHeat4 L t (z.1 - z.2)
  have hP : Measurable P := (compactTorusHeat4_measurable L t).comp (measurable_fst.sub measurable_snd)
  have hP₀ : ∀ z, 0 ≤ P z := fun _ => periodHeat4Real_nonneg _ _ _
  let B := (torusHeatKernel_bounded (L := L) ht).choose
  have hB := (torusHeatKernel_bounded (L := L) ht).choose_spec
  have hBound (z : PAMTorus L × PAMTorus L) : ‖P z‖ ≤ B := by
    rw [← Complex.norm_real]
    exact hB.2 z
  have hCont : ‖torusHeatIntegralOperator (L := L) t ht‖ ≤ 1 := by
    rw [torusHeatIntegralOperator_eq_fourier]
    exact torusFourierHeat_norm_le t ht.le
  exact boundedIntegralKernelOperator_norm_le_of_domination
    (compactTorusDysonKernel_measurable hU hM hUM ht)
    (compactTorusDysonKernel_bounded U hM hUM ht).choose_spec.1
    (compactTorusDysonKernel_bounded U hM hUM ht).choose_spec.2
    hP hB.1 hBound hP₀ hCont (Real.exp_nonneg _) (fun z =>
      (compactTorusDysonKernel_norm_bound U hM hUM ht z).trans_eq (mul_comm _ _))

end PAM4D
