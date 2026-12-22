import Critical.MaskedHS
import Critical.HilbertProduct
import Critical.Fourier

/-! Four-dimensional Gaussian column bounds. The kernel tail enters
quadratically in the Hilbert–Schmidt estimate for the spatial cutoff. -/
noncomputable section
namespace Critical.Cube
open FixedMass PAM4D MeasureTheory Screen.CutHeat
open scoped FixedMass ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 550000

private theorem scale_freq {σ : ℝ} (hσ : 0 < σ) (k : Grid 4) :
    Real.exp (-σ * frequency k) =
      gaussianProfile ((2*Real.pi)^2) (gridPoint (Real.sqrt σ) k) := by
  have hf : periodicFrequency 1 k = (2 * Real.pi) • gridPoint 1 k := by
    funext j
    simp [periodicFrequency,gridPoint,Pi.smul_apply]
  have hg : gridPoint (Real.sqrt σ) k = Real.sqrt σ • gridPoint 1 k := by
    funext j
    simp [gridPoint,Pi.smul_apply]
  change Real.exp (-σ*squareSum (periodicFrequency 1 k)) = _
  rw [gaussianProfile,hg,hf,squareSum_smul,squareSum_smul,Real.sq_sqrt hσ.le]
  congr 1
  ring

theorem heat_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ}, 0 < σ → σ ≤ 1 →
    ∀ s : Finset (Grid 4), (∑ k ∈ s, Real.exp (-σ * frequency k)) ≤ C/σ^2 := by
  obtain ⟨C,hC,h⟩ := gaussianProfile_lattice_bound (a := (2*Real.pi)^2) (by positivity)
  refine ⟨2*C.toReal,by positivity,?_⟩
  intro σ hσ h₁ s
  have hm : (Real.sqrt σ)⁻¹ ^ 4 = σ⁻¹ ^ 2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,inv_pow,Real.sq_sqrt hσ.le]
  have hh : (∑' k : Grid 4, ENNReal.ofReal (Real.exp (-σ * frequency k))) ≤
      C * (1 + ENNReal.ofReal (σ⁻¹ ^ 2)) := by
    simpa only [scale_freq hσ,sub_zero,hm] using h _ (Real.sqrt_pos.mpr hσ) (0 : Coordinates 4)
  have hf : C * (1 + ENNReal.ofReal (σ⁻¹ ^ 2)) < ⊤ :=
    ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.ofReal_lt_top⟩)
  have hb := ENNReal.toReal_mono hf.ne ((ENNReal.sum_le_tsum s).trans hh)
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (sq_nonneg _)] at hb
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hb
  have hi := one_le_pow₀ ((one_le_inv₀ hσ).mpr h₁) (n := 2)
  calc
    _ ≤ C.toReal * (1 + σ⁻¹^2) := hb
    _ ≤ C.toReal * (σ⁻¹^2 + σ⁻¹^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hi _) ENNReal.toReal_nonneg
    _ = _ := by rw [inv_pow]; ring

private theorem heat_sq {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z => ‖torusHeatKernel 1 σ z‖^2)
      ((volume : Measure UnitTorus).prod volume) := by
  have hB := (torusHeatKernel_bounded (L := 1) hσ).choose_spec
  exact (memLp_two_iff_integrable_sq_norm (torusHeatKernel_measurable _).aestronglyMeasurable).mp
    (MemLp.of_bound (torusHeatKernel_measurable _).aestronglyMeasurable _ (.of_forall hB.2))

theorem heat_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : ℝ} (hσ : 0 < σ), σ ≤ 1 →
    hsBound hσ ≤ C/σ^2 := by
  obtain ⟨C,hC,h⟩ := periodHeat4Real_uniform
  refine ⟨2*C,by positivity,?_⟩
  intro σ hσ h₁
  have hi := one_le_pow₀ ((one_le_inv₀ hσ).mpr h₁) (n := 2)
  have hb (z : UnitTorus × UnitTorus) : H σ z ≤ 2*C/σ^2 := by
    refine (h zero_lt_one hσ (torusRepresentative4 1 (z.1-z.2))).trans ?_
    rw [inv_one,one_pow]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) hC).trans_eq ?_
    rw [inv_pow]
    ring
  have hc : Continuous (H σ) :=
    (uvCompactTorusHeat4_continuous hσ).comp (continuous_fst.sub continuous_snd)
  have hI := (continuous_const.mul hc :
    Continuous (fun z => (2*C/σ^2)*H σ z)).integrable_of_hasCompactSupport
      (μ := (volume : Measure UnitTorus).prod volume) (HasCompactSupport.of_compactSpace _)
  refine (integral_mono (heat_sq hσ) hI (fun z => ?_)).trans_eq ?_
  · rw [heat_norm,sq]
    exact mul_le_mul_of_nonneg_right (hb z) (heat_nonneg σ z)
  · rw [integral_prod _ hI]
    simp only [integral_const_mul,row_mass hσ,mul_one,integral_const,Measure.real_def,
      measure_univ,ENNReal.toReal_one,one_smul]

theorem cutting {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    {χ : UnitTorus × UnitTorus → ℝ} (hm : Measurable χ)
    (hc : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1) (hcore : ∀ x y, dist x y ≤ R → χ (x,y) = 1) :
    ColumnBound (torusOperatorFourierBasis 1)
      (torusFourierHeat (L := 1) σ hσ.le - operator hσ hm hc)
      ((4 * Real.exp (-(R^2)/(8*σ)))^2 * hsBound (show 0 < 2*σ by positivity)) := by
  intro s
  rw [← torusHeatIntegralOperator_eq_fourier σ hσ,torusHeatIntegralOperator,operator,
    boundedIntegralKernelOperator_sub]
  refine (kernel_hs _ _ _ (torusOperatorFourierBasis 1).orthonormal s).trans ?_
  let B := 4 * Real.exp (-(R^2)/(8*σ))
  have hi := (heat_sq (show 0 < 2*σ by positivity)).const_mul (B^2)
  rw [hsBound,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi (.of_forall fun z => ?_)
  change ‖(torusHeatKernel 1 σ - Screen.CutHeat.kernel σ χ) z‖^2 ≤
    B^2 * ‖torusHeatKernel 1 (2*σ) z‖^2
  rw [← mul_pow,heat_norm]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((tail_eq σ hc z).trans_le (gaussian_tail hσ hR hc hcore z)) 2

end Critical.Cube

