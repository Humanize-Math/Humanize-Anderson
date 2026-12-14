import FixedMass.PhysicalNonlinearInitialIdentity
import FixedMass.PhysicalNonlinearCenteredPath
import FixedMass.PhysicalScreeningEmptySchedule

/-! Initial branch after centering. The deterministic counterterm cancels
and the physically tested uncut Gaussian already has zero mean. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem integrable_microscopicGaussianPairing_and_mean_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (g : ℝ) (ψ : C(UnitTorus, ℝ)) :
    Integrable (microscopicGaussianPairing φ W ε g ψ) P ∧
      (∫ p, microscopicGaussianPairing φ W ε g ψ p ∂P) = 0 := by
  let F := ∫ x, ψ x • φ.test hε x
  have h : microscopicGaussianPairing φ W ε g ψ =ᵐ[P] fun p ↦ g*W.evaluate F p := by
    filter_upwards [ae_integral_mollified_actual_noise_test W φ hε ψ] with p hp
    simp only [microscopicGaussianPairing,F,hp]
  refine ⟨((whiteNoise_terminal_memLp_two W F).integrable (by norm_num)).const_mul g |>.congr h.symm,?_⟩
  rw [integral_congr_ae h,integral_const_mul,whiteNoise_terminalMean_eq_zero W F,mul_zero]

theorem centeredKernelStatistic_sub_constant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : Integrable A P) (c : ℝ) (p : Ω) :
    centeredKernelStatistic P (fun ω ↦ A ω-c) p = centeredKernelStatistic P A p := by
  rw [centeredKernelStatistic,centeredKernelStatistic,integral_sub hA (integrable_const c),
    integral_const,measureReal_univ_eq_one,one_smul]
  ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem centered_physicalInitialTest_eq_gaussian_add_corrections
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m ρ δ α B : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hδ : 0 < δ) (hα : 0 < α) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength : ℝ) {ε : ℝ} (hε : 0 < ε) (counterterm : ℝ)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*ρ^2 ≤ s i) (ht : ∀ i, α*ρ^2 ≤ t i) :
    let hθ := mul_pos hα (sq_pos_of_pos hρ)
    let F := physicalMixedHeatTensorFunctional c f k s t (fun i ↦ hθ.le.trans (hs i)) (fun i ↦ hθ.le.trans (ht i))
    let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let ψ := diagonalTensorTest c (fun i ↦ unitCoarseResidualHeatTest (s i) (f i))
      (fun i ↦ unitCoarseResidualHeatTest (t i) (k i))
    let G := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
    let T (ω : Ω) := ∫ x, ψ x*physicalInitialTruncationError φ W B strength ε ω x
    let Q := physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hρ hθ U)
      (physicalResidualTensorTest c f k s t (α*ρ^2)) univ
    let V (ω : Ω) := F (effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω))
    (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hρ δ (U.operator ω)) →
    Integrable T P ∧ Integrable Q P ∧
      ∀ ω, centeredKernelStatistic P V ω = G ω+centeredKernelStatistic P T ω+centeredKernelStatistic P Q ω := by
  intro hθ F U ψ G T Q V hGap
  have hIV : Integrable V P :=
    integrable_physicalMixedHeatTensorFunctional_effectivePotential_of_gap hm hρ hδ U hGap c f k s t _ _
  have hIU : Integrable (fun ω ↦ F (U.operator ω)) P := by
    apply (integrable_const (‖F‖*U.bound)).mono'
    · exact (measurable_physicalMixedHeatTensorFunctional_apply_family U.operator U.operator_measurable c f k s t _ _).aestronglyMeasurable
    · exact ae_of_all _ fun ω ↦ (F.le_opNorm (U.operator ω)).trans (mul_le_mul_of_nonneg_left (U.operator_norm_le ω) (norm_nonneg _))
  have hIQ : Integrable Q P := by
    apply (hIV.sub hIU).congr
    filter_upwards with ω
    have h := physicalInitialQuadraticPairing_residualTensor_eq_tested_operator hm hρ hα U ω c f k s t hs ht
    exact (h.trans (F.map_sub _ _)).symm
  obtain ⟨hIG,hMean⟩ := integrable_microscopicGaussianPairing_and_mean_zero φ W hε (coupling strength ε) ψ
  let D := counterterm*(∫ x, ψ x)
  have hEq (ω : Ω) : V ω = G ω+T ω+Q ω-D :=
    physicalInitialTest_eq_gaussian_add_corrections hm hρ hα hB φ W strength ε counterterm c f k s t hs ht ω
  have hIT : Integrable T P := by
    apply (((hIV.sub hIG).sub hIQ).add (integrable_const D)).congr
    exact ae_of_all _ fun ω ↦ by
      change V ω-G ω-Q ω+D = T ω
      linarith only [hEq ω]
  refine ⟨hIT,hIQ,?_⟩
  intro ω
  let A (p : Ω) := G p+T p+Q p
  change Integrable G P at hIG
  have hIA : Integrable A P := (hIG.add hIT).add hIQ
  have hI₀ : Integrable (fun p ↦ G p+T p) P := hIG.add hIT
  rw [show V = fun p ↦ A p-D from funext hEq,centeredKernelStatistic_sub_constant hIA D]
  change centeredKernelStatistic P (fun p ↦ G p+T p+Q p) ω = _
  rw [centeredKernelStatistic_add hI₀ hIQ,centeredKernelStatistic_add hIG hIT]
  rw [show centeredKernelStatistic P G ω = G ω by rw [centeredKernelStatistic,hMean,sub_zero]]

end FixedMass
