import FixedMass.PhysicalNonlinearTestPairing
import FixedMass.PhysicalInitialTruncationError
import FixedMass.PhysicalInitialQuadraticPairing
import FixedMass.PhysicalCoarseGaussianBranch

/-! Initial branch of the exact §5 decomposition. The uncut Gaussian
and both initial corrections use the original white-noise sample. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem re_inner_torusMultiplication_eq_integral (f k : C(UnitTorus, ℝ)) (w : C(UnitTorus, ℂ)) :
    (⟪unitCoarseTestL2 f,torusMultiplication w (unitCoarseTestL2 k)⟫_ℂ).re =
      ∫ x, f x*k x*(w x).re := by
  let F := unitCoarseTestL2 f
  let K := unitCoarseTestL2 k
  let H (x : UnitTorus) := ((f x*k x : ℝ) : ℂ)*w x
  have hI : Integrable H := ((Complex.continuous_ofReal.comp (f.continuous.mul k.continuous)).mul
    w.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : ⟪F,torusMultiplication w K⟫_ℂ = ∫ x, H x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [unitCoarseTestL2_ae_coe f,unitCoarseTestL2_ae_coe k,torusMultiplication_coe w K] with x hF hK hV
    change F x = (f x : ℂ) at hF
    change K x = (k x : ℂ) at hK
    rw [RCLike.inner_apply,hF,hV,hK]
    simp only [Complex.star_def,Complex.conj_ofReal,H,Complex.ofReal_mul]
    ring
  change (⟪F,torusMultiplication w K⟫_ℂ).re = _
  rw [h,← show (∫ x, (H x).re) = (∫ x, H x).re from integral_re (𝕜 := ℂ) hI]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [H,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero])

set_option maxHeartbeats 850000 in
theorem physicalMixedHeatTensorFunctional_torusMultiplication
    {I : Type*} [Fintype I] (c : I → ℝ) (f k : I → C(UnitTorus, ℝ))
    (s t : I → ℝ) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) (w : C(UnitTorus, ℂ)) :
    let ψ := diagonalTensorTest c (fun i ↦ unitCoarseResidualHeatTest (s i) (f i))
      (fun i ↦ unitCoarseResidualHeatTest (t i) (k i))
    physicalMixedHeatTensorFunctional c f k s t hs ht (torusMultiplication w) = ∫ x, ψ x*(w x).re := by
  intro ψ
  let F (i : I) := unitCoarseResidualHeatTest (s i) (f i)
  let K (i : I) := unitCoarseResidualHeatTest (t i) (k i)
  have hF (i : I) : unitCoarseTestL2 (F i) = torusFourierHeat (s i) (hs i) (unitCoarseTestL2 (f i)) :=
    unitCoarseTestL2_residualHeatTest (hs i) (f i)
  have hK (i : I) : unitCoarseTestL2 (K i) = torusFourierHeat (t i) (ht i) (unitCoarseTestL2 (k i)) :=
    unitCoarseTestL2_residualHeatTest (ht i) (k i)
  let A (i : I) (x : UnitTorus) := c i*(F i x*K i x*(w x).re)
  have hA (i : I) : Integrable (A i) :=
    (continuous_const.mul (((F i).continuous.mul (K i).continuous).mul
      (Complex.continuous_re.comp w.continuous))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∑ i, ∫ x, A i x := by
      rw [physicalMixedHeatTensorFunctional_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hF i,← hK i,re_inner_torusMultiplication_eq_integral,← integral_const_mul]
    _ = ∫ x, ∑ i, A i x := (integral_finset_sum _ (fun i _ ↦ hA i)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun x ↦ by
      change ∑ i, A i x = diagonalTensorTest c F K x*(w x).re
      rw [diagonalTensorTest_apply]
      change _ = (∑ i, c i*F i x*K i x)*(w x).re
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ ↦ by dsimp only [A]; ring))

set_option maxHeartbeats 1300000 in
theorem physicalInitialQuadraticPairing_residualTensor_eq_tested_operator
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {m ρ α : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hα : 0 < α) (U : ScreeningPotentialSection Ω) (ω : Ω)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*ρ^2 ≤ s i) (ht : ∀ i, α*ρ^2 ≤ t i) :
    let hθ := mul_pos hα (sq_pos_of_pos hρ)
    let F := physicalMixedHeatTensorFunctional c f k s t
      (fun i ↦ hθ.le.trans (hs i)) (fun i ↦ hθ.le.trans (ht i))
    let V := effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
    physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hρ hθ U)
      (physicalResidualTensorTest c f k s t (α*ρ^2)) univ ω = F (V-U.operator ω) := by
  intro hθ F V
  have hK (p : UnitTorus × UnitTorus) : physicalQuadraticCorrectionKernel hm hρ hθ U (p,ω) =
      (physicalHeatSmoothedKernel hθ (V-U.operator ω) p).re := by
    rw [physicalQuadraticCorrectionKernel,physicalHeatSmoothedKernel_sub_operator]
  have hPair : physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hρ hθ U)
      (physicalResidualTensorTest c f k s t (α*ρ^2)) univ ω =
      physicalFullKernelCellPairing hθ (fun _ : Ω ↦ V-U.operator ω)
        (physicalResidualTensorTest c f k s t (α*ρ^2)) univ ω := by
    unfold physicalKernelSourceCellPairing physicalFullKernelCellPairing
    exact integral_congr_ae (ae_of_all _ fun p ↦
      congrArg (fun v : ℝ ↦ physicalResidualTensorTest c f k s t (α*ρ^2) p*v) (hK p))
  rw [hPair,physicalFullKernelCellPairing_residualTensor_eq_operator hθ _ c f k s t hs ht,
    physicalMixedHeatTensorFunctional_apply]

set_option maxHeartbeats 1600000 in
theorem physicalInitialTest_eq_gaussian_add_corrections
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
    {m ρ α B : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hα : 0 < α) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength ε counterterm : ℝ)
    (c : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*ρ^2 ≤ s i) (ht : ∀ i, α*ρ^2 ≤ t i) (ω : Ω) :
    let hθ := mul_pos hα (sq_pos_of_pos hρ)
    let F := physicalMixedHeatTensorFunctional c f k s t (fun i ↦ hθ.le.trans (hs i)) (fun i ↦ hθ.le.trans (ht i))
    let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let ψ := diagonalTensorTest c (fun i ↦ unitCoarseResidualHeatTest (s i) (f i))
      (fun i ↦ unitCoarseResidualHeatTest (t i) (k i))
    let G := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
    let T (ω : Ω) := ∫ x, ψ x*physicalInitialTruncationError φ W B strength ε ω x
    let Q := physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hρ hθ U)
      (physicalResidualTensorTest c f k s t (α*ρ^2)) univ
    let V := effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
    F V = G ω+T ω+Q ω-counterterm*(∫ x, ψ x) := by
  intro hθ F U ψ G T Q V
  let ξ := φ.sample W ε ω
  let w := clampedPotential B strength ε ξ-ContinuousMap.const UnitTorus (counterterm : ℂ)
  have hU : U.operator ω = torusMultiplication w := clampedScreeningInitial_operator_eq hB
    strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω
  have hPa : F (U.operator ω) = ∫ x, ψ x*(w x).re := by
    rw [hU]
    exact physicalMixedHeatTensorFunctional_torusMultiplication c f k s t _ _ w
  have hQ : Q ω = F V-F (U.operator ω) := by
    exact (physicalInitialQuadraticPairing_residualTensor_eq_tested_operator hm hρ hα U ω c f k s t hs ht).trans (F.map_sub _ _)
  let g (x : UnitTorus) := coupling strength ε*(ξ x).re
  let e (x : UnitTorus) := physicalInitialTruncationError φ W B strength ε ω x
  have hcG : Continuous g := continuous_const.mul (Complex.continuous_re.comp ξ.continuous)
  have hcE : Continuous e := (Complex.continuous_re.comp (clampedPotential B strength ε ξ).continuous).sub hcG
  have hI (u : UnitTorus → ℝ) (hu : Continuous u) : Integrable (fun x ↦ ψ x*u x) :=
    (ψ.continuous.mul hu).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPw (x : UnitTorus) : ψ x*(w x).re = ψ x*g x+ψ x*e x-ψ x*counterterm := by
    simp only [w,ContinuousMap.sub_apply,ContinuousMap.const_apply,Complex.sub_re,Complex.ofReal_re,
      g,e,physicalInitialTruncationError,initialClampedValue,ξ]
    ring
  have hPI : F (U.operator ω) = G ω+T ω-counterterm*(∫ x, ψ x) := by
    rw [hPa]
    simp_rw [hPw]
    have hIc : Integrable (fun x ↦ ψ x*counterterm) (volume : Measure UnitTorus) := hI (fun _ ↦ counterterm) continuous_const
    have hInt : (∫ x, ψ x*g x+ψ x*e x-ψ x*counterterm) =
        (∫ x, ψ x*g x+ψ x*e x)-(∫ x, ψ x*counterterm) :=
      integral_sub ((hI g hcG).add (hI e hcE)) hIc
    rw [hInt,integral_add (hI g hcG) (hI e hcE),integral_mul_const]
    change (∫ x, ψ x*(coupling strength ε*(ξ x).re)) + T ω - (∫ x, ψ x)*counterterm = _
    simp_rw [show ∀ x, ψ x*(coupling strength ε*(ξ x).re) = coupling strength ε*(ψ x*(ξ x).re) from fun _ ↦ by ring]
    rw [integral_const_mul]
    change _ = coupling strength ε*(∫ x, ψ x*(ξ x).re)+T ω-counterterm*(∫ x, ψ x)
    ring
  linarith only [hQ,hPI]

end FixedMass
