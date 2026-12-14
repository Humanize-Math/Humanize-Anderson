import FixedMass.MicroscopicGaussianMGF
import FixedMass.PhysicalCoarseDilatedHeatBounds
import FixedMass.PhysicalCoarseDiagonalHeatLimit

/-! The raw Gaussian branch of v9, §5.1, with the same finite mixed-time
test family and physical/rescaled Haar normalization as the coarse branch. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def coarsePeriodicHeatTensor {I : Type*} [Fintype I] {L : ℝ} [Fact (0 < L)]
    (a : I → ℝ) (f k : I → C(PAMTorus L, ℝ)) : C(PAMTorus L × PAMTorus L, ℝ) :=
  ⟨fun p ↦ ∑ i, a i*f i p.1*k i p.2,
    continuous_finset_sum _ (fun i _ ↦
      (continuous_const.mul ((f i).continuous.comp continuous_fst)).mul ((k i).continuous.comp continuous_snd))⟩

theorem unitCoarseDilatedPairTest_tensor {I : Type*} [Fintype I] {r : ℝ} [Fact (0 < (1 : ℝ)/r)]
    (a : I → ℝ) (f k : I → C(PAMTorus (1/r), ℝ)) :
    unitCoarseDilatedPairTest (coarsePeriodicHeatTensor a f k) =
      physicalCoarseTensorTest (fun i ↦ r⁻¹^2*a i) (fun i ↦ unitCoarseDilatedTest (f i))
        (fun i ↦ unitCoarseDilatedTest (k i)) := by
  ext p
  simp only [unitCoarseDilatedPairTest,coarsePeriodicHeatTensor,physicalCoarseTensorTest,
    unitCoarseDilatedTest,ContinuousMap.coe_mk,Finset.mul_sum,mul_assoc]

theorem diagonalTensorTest_apply {I : Type*} [Fintype I] (a : I → ℝ)
    (f k : I → C(UnitTorus, ℝ)) (x : UnitTorus) :
    diagonalTensorTest a f k x = physicalCoarseTensorTest a f k (x,x) := by
  simp only [diagonalTensorTest,ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    smul_eq_mul,physicalCoarseTensorTest,ContinuousMap.coe_mk,mul_assoc]

set_option maxHeartbeats 850000 in
theorem microscopicGaussianPairing_diagonalTensor_eq_operator
    {Ω I : Type*} [Fintype I] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε g : ℝ) (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (ω : Ω) :
    microscopicGaussianPairing φ W ε g (diagonalTensorTest a f k) ω =
      ∑ i, a i*(⟪unitCoarseTestL2 (f i),
        torusMultiplication ((g : ℂ) • φ.sample W ε ω) (unitCoarseTestL2 (k i))⟫_ℂ).re := by
  let F (i : I) := unitCoarseTestL2 (f i)
  let K (i : I) := unitCoarseTestL2 (k i)
  let ξ := φ.sample W ε ω
  let M := torusMultiplication ((g : ℂ) • ξ)
  have hPair (i : I) : (⟪F i,M (K i)⟫_ℂ).re = g * ∫ x, f i x*k i x*(ξ x).re := by
    let h (x : UnitTorus) := ((f i x*k i x : ℝ) : ℂ)*(g : ℂ)*ξ x
    have hI : Integrable h := ((((Complex.continuous_ofReal.comp ((f i).continuous.mul (k i).continuous)).mul
      continuous_const).mul ξ.continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hInn : ⟪F i,M (K i)⟫_ℂ = ∫ x, h x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [unitCoarseTestL2_ae_coe (f i),unitCoarseTestL2_ae_coe (k i),
        torusMultiplication_coe ((g : ℂ) • ξ) (K i)] with x hF hK hV
      change F i x = (f i x : ℂ) at hF
      change K i x = (k i x : ℂ) at hK
      change M (K i) x = ((g : ℂ) • ξ) x * K i x at hV
      rw [RCLike.inner_apply,hF,hV,hK]
      simp only [Complex.star_def,Complex.conj_ofReal,ContinuousMap.smul_apply,smul_eq_mul,h,Complex.ofReal_mul]
      ring
    have hRe := integral_re (𝕜 := ℂ) hI
    change (∫ x, (h x).re) = (∫ x, h x).re at hRe
    rw [hInn,← hRe,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [h,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        mul_zero,add_zero]
      ring)
  have hInt (i : I) : Integrable (fun x ↦ a i*(f i x*k i x)*(ξ x).re) :=
    ((continuous_const.mul ((f i).continuous.mul (k i).continuous)).mul
      (Complex.continuous_re.comp ξ.continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change g*(∫ x, diagonalTensorTest a f k x*(ξ x).re) = _
  simp only [diagonalTensorTest_apply,physicalCoarseTensorTest,ContinuousMap.coe_mk]
  have hS (x : UnitTorus) : (∑ i, a i*f i x*k i x)*(ξ x).re =
      ∑ i, a i*(f i x*k i x)*(ξ x).re := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hS]
  rw [integral_finset_sum _ (fun i _ ↦ hInt i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (∫ x, a i*(f i x*k i x)*(ξ x).re) = a i * ∫ x, f i x*k i x*(ξ x).re by
    simp only [mul_assoc,integral_const_mul]]
  exact (show g*(a i*∫ x, f i x*k i x*(ξ x).re) = a i*(g*∫ x, f i x*k i x*(ξ x).re) by ring).trans
    (congrArg (a i * ·) (hPair i).symm)

set_option maxHeartbeats 850000 in
theorem norm_sq_unitCoarseDilated_diagonalTensorTest {I : Type*} [Fintype I] {r : ℝ}
    [Fact (0 < (1 : ℝ)/r)] (hr : 0 < r)
    (a : I → ℝ) (f k : I → C(PAMTorus (1/r), ℝ)) :
    let F := diagonalTensorTest (fun i ↦ r⁻¹^2*a i)
      (fun i ↦ unitCoarseDilatedTest (f i)) (fun i ↦ unitCoarseDilatedTest (k i))
    ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ F‖^2 =
      ∫ x : PAMTorus (1/r), (∑ i, a i*f i x*k i x)^2 := by
  intro F
  have h := realL2_norm_sq_eq_integral (ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ F)
  rw [h]
  have hI : (∫ x, (ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ F) x^2) = ∫ x, F x^2 := by
    exact integral_congr_ae ((ContinuousMap.coeFn_toLp (𝕜 := ℝ) (volume : Measure UnitTorus) F).mono
      (fun _ hx ↦ congrArg (fun y : ℝ ↦ y^2) hx))
  rw [hI]
  simp_rw [F,diagonalTensorTest_apply,← unitCoarseDilatedPairTest_tensor]
  exact integral_sq_unitCoarseDilatedPair_diagonal hr (coarsePeriodicHeatTensor a f k)

theorem normalized_microscopicGaussianPairing_dilated_tensor_log_mgf_le
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {r ε z : ℝ} [Fact (0 < (1 : ℝ)/r)] (hr : 0 < r) (hε : 0 < ε) (hε₁ : ε < 1) (hz : 0 < z)
    (θ strength : ℝ) (a : I → ℝ) (f k : I → C(PAMTorus (1/r), ℝ)) :
    let ψ := diagonalTensorTest (fun i ↦ r⁻¹^2*a i)
      (fun i ↦ unitCoarseDilatedTest (f i)) (fun i ↦ unitCoarseDilatedTest (k i))
    let L := logCutoff ε
    let Z := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
    Real.log (mgf Z P (θ*L*z)) / (L*z^2) ≤ θ^2/2*strength^2 *
      ∫ x : PAMTorus (1/r), (∑ i, a i*f i x*k i x)^2 := by
  intro ψ L Z
  have h := normalized_microscopicGaussianPairing_diagonalTensor_log_mgf_le φ W hε hε₁ hz θ strength
    (fun i ↦ r⁻¹^2*a i) (fun i ↦ unitCoarseDilatedTest (f i)) (fun i ↦ unitCoarseDilatedTest (k i))
  have hEq := norm_sq_unitCoarseDilated_diagonalTensorTest hr a f k
  exact h.trans_eq (congrArg (fun x : ℝ ↦ θ^2/2*strength^2*x) hEq)

set_option maxHeartbeats 1300000 in
theorem eventually_normalized_microscopicGaussianPairing_heatTensor_log_mgf_le
    {Ω I ι : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {l : Filter ι} [l.IsCountablyGenerated]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (r ε z : ι → ℝ) (hr : ∀ i, 0 < r i) (hPeriod : Tendsto (fun i ↦ 1/r i) l atTop)
    (hε : ∀ᶠ i in l, 0 < ε i ∧ ε i < 1) (hz : ∀ᶠ i in l, 0 < z i)
    (θ strength : ℝ) (a : I → ℝ)
    (f k : I → Coordinates 4 → ℝ)
    (hf : ∀ j, Measurable (f j)) (hk : ∀ j, Measurable (k j))
    (hfi : ∀ j, Integrable (f j)) (hki : ∀ j, Integrable (k j))
    (s u : I → ι → ℝ) (s₀ u₀ : I → ℝ) (hs : ∀ j i, 0 < s j i) (hu : ∀ j i, 0 < u j i)
    (hs₀ : ∀ j, 0 < s₀ j) (hu₀ : ∀ j, 0 < u₀ j)
    (hSLim : ∀ j, Tendsto (s j) l (𝓝 (s₀ j))) (hULim : ∀ j, Tendsto (u j) l (𝓝 (u₀ j)))
    {τ T R : ℝ} (hτ : 0 < τ) (hT : 0 < T) (hR : 0 ≤ R)
    (hWindow : ∀ᶠ i in l, ∀ j, s j i ∈ Icc τ T ∧ u j i ∈ Icc τ T)
    (hSuppF : ∀ j y, R < ‖y‖ → f j y = 0) (hSuppK : ∀ j y, R < ‖y‖ → k j y = 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, letI : Fact (0 < (1 : ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
      let F (j : I) := unitCoarseDilatedHeatProfile (r := r i) (hs j i) (f j) (hf j) (hfi j)
      let K (j : I) := unitCoarseDilatedHeatProfile (r := r i) (hu j i) (k j) (hk j) (hki j)
      let ψ := diagonalTensorTest (fun j ↦ (r i)⁻¹^2*a j) F K
      let L := logCutoff (ε i)
      let Z := microscopicGaussianPairing φ W (ε i) (coupling strength (ε i)) ψ
      Real.log (mgf Z P (θ*L*z i)) / (L*(z i)^2) ≤ θ^2/2*strength^2 *
        (∫ x, (∑ j, a j*coarseEuclideanHeatProfile (s₀ j) (f j) x*
          coarseEuclideanHeatProfile (u₀ j) (k j) x)^2) + η := by
  have hD := tendsto_coarsePeriodic_heatTensor_diagonal_sq_integral (fun i ↦ 1/r i)
    (fun i ↦ one_div_pos.mpr (hr i)) hPeriod a f k s u s₀ u₀ hs₀ hu₀ hSLim hULim hτ hT hR
    hWindow hf hk hfi hki hSuppF hSuppK
  have hDη := (hD.const_mul (θ^2/2*strength^2)).eventually_le_const (lt_add_of_pos_right _ hη)
  filter_upwards [hε,hz,hDη] with i hi hiZ hiD
  letI : Fact (0 < (1 : ℝ)/r i) := ⟨one_div_pos.mpr (hr i)⟩
  let F (j : I) := coarsePeriodicHeatProfileContinuous (L := 1/r i) (hs j i) (f j) (hf j) (hfi j)
  let K (j : I) := coarsePeriodicHeatProfileContinuous (L := 1/r i) (hu j i) (k j) (hk j) (hki j)
  exact (normalized_microscopicGaussianPairing_dilated_tensor_log_mgf_le φ W (hr i) hi.1 hi.2 hiZ θ strength a F K).trans hiD

end FixedMass
