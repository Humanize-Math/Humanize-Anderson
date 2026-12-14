import FixedMass.PhysicalMeanUpwardTransport
import FixedMass.PhysicalMeanProjectedBinary
import FixedMass.PhysicalMeanConnectorNorm

/-! Combined weighted estimate of the two actual spatial contributions
to the projected mean generator at a later heat radius. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalProjectedMeanSource_transport_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {m r R M : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r < R → r ≤ 1 → 0 ≤ M →
      ∀ (V : Ω → UnitTorusOperator), (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let t := α*r^2
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := physicalResidualConnector m α (r^2)
      let Y := physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder
      let Z := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder
      let a := r^2*‖physicalArityFullMass P ht V 1‖
      let y := ordinaryCumulantNorm 1 r (removeCumulantDiagonal t Y)
      let z := ordinaryCumulantNorm 2 r (removeCumulantDiagonal t Z)
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      (∀ u,Y (-u) = Y u) → (∀ u,Z (-u) = Z u) →
      ordinaryCumulantNorm 1 R (removeCumulantDiagonal (α*R^2)
        (compactRelativeSmoothing4 1 (α*(R^2-r^2)) (fun w ↦ meanUpwardRelativeSource Z K w +
          relativeKernelConvolution (relativeKernelConvolution Y (fun u ↦ K (u 0))) Y w))) ≤
        C*(z+(a^2+a*y+(r/R)^2*y^2)) := by
  obtain ⟨A,hA,hUp⟩ := exists_physicalMeanUpwardRelative_projected_transport_le hα hα'
  obtain ⟨B,hB,hBinary⟩ := exists_meanProjectedBinary_transport_le hα
  obtain ⟨D,hD,hKnorm⟩ := exists_physicalMeanConnector_weightedL1_le hα.le hα'
  refine ⟨A+B*D,add_nonneg hA (mul_nonneg hB hD),?_⟩
  intro Ω _ P _ m r R M hm hr hrR hr₁ hM V hV hVB t ht K Y Z a y z hSta hYE hZE
  let d := α*(R^2-r^2)
  let K' (z : Fin 1 → UnitTorus) := K (z 0)
  let U := meanUpwardRelativeSource Z K
  let B' := relativeKernelConvolution (relativeKernelConvolution Y K') Y
  have hR : 0 < R := hr.trans hrR
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos (by linarith) (sq_pos_of_pos hr))))
  have hKE (x : UnitTorus) : K (-x) = K x := congrArg (fun c : ℝ ↦
    ((2*r^2*Real.exp (-(r^2)*m) : ℝ) : ℂ)*(c : ℂ))
      (compactTorusHeat4_even 1 (smoothingResidualTime α (r^2)) x)
  have hY : Continuous Y := wilsonEndpointRelativeProfile_continuous physicalMeanEndpointOrder.symm
    (continuous_physicalHeatCumulant_of_operator_bound P ht hM _
      (fun _ ↦ hV) (fun _ ↦ hVB))
  have hZ : Continuous Z := wilsonEndpointRelativeProfile_continuous coarseCovarianceOrder.symm
    (continuous_physicalHeatCumulant_of_operator_bound P ht hM _
      (fun _ ↦ hV) (fun _ ↦ hVB))
  have hMass : (∫ w,Y w) = physicalArityFullMass P ht V 1 := by
    let F := physicalHeatCumulant P ht (fun _ : Fin 1 ↦ V)
    have h := wilsonEndpointRelativeMass_eq_global physicalMeanEndpointOrder.symm F
      (continuous_physicalHeatCumulant_of_operator_bound P ht hM _ (fun _ ↦ hV) (fun _ ↦ hVB)) hSta
    simpa only [one_pow,one_smul,F,physicalArityFullMass,wilsonEndpointRelativeProfile,
      physicalRelativeCumulant,Equiv.symm_symm,Y] using h
  have hU : Continuous U := continuous_meanUpwardRelativeSource Z K hZ hK
  have hK' : Continuous K' := hK.comp (continuous_apply 0)
  have hB' : Continuous B' :=
    continuous_relativeKernelConvolution (continuous_relativeKernelConvolution hY hK') hY
  let U' := compactRelativeSmoothing4 1 d U
  let B'' := compactRelativeSmoothing4 1 d B'
  have hHeat : Continuous (fun w : Fin 1 → UnitTorus ↦ (compactDiagonalProfile4 1 d w : ℂ)) :=
    Complex.continuous_ofReal.comp (wilsonCompactDiagonalProfile4_continuous hd)
  have hU' : Continuous U' := continuous_relativeKernelConvolution hHeat hU
  have hB'' : Continuous B'' := continuous_relativeKernelConvolution hHeat hB'
  have hSplit : compactRelativeSmoothing4 1 d (fun w ↦ U w+B' w) = fun w ↦ U' w+B'' w :=
    relativeKernelConvolution_add_right hHeat hU hB'
  change ordinaryCumulantNorm 1 R (removeCumulantDiagonal (α*R^2)
    (compactRelativeSmoothing4 1 d (fun w ↦ U w+B' w))) ≤ _
  rw [hSplit]
  change ordinaryCumulantNorm 1 R (wilsonRelativeZeroMass (α*R^2) (fun w ↦ U' w+B'' w)) ≤ _
  rw [wilsonRelativeZeroMass_add (α*R^2) (hU'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hB''.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hp := mul_pos hα (sq_pos_of_pos hR)
  let Q₀ := wilsonRelativeZeroMass (α*R^2) U'
  let Q₁ := wilsonRelativeZeroMass (α*R^2) B''
  have hTri : ordinaryCumulantNorm 1 R (fun w ↦ Q₀ w+Q₁ w) ≤
      ordinaryCumulantNorm 1 R Q₀ + ordinaryCumulantNorm 1 R Q₁ := by
    unfold ordinaryCumulantNorm scaledCumulantNorm
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (uvWeightedL1_add_le_continuous hR 8
      (wilsonRelativeZeroMass_continuous hp hU') (wilsonRelativeZeroMass_continuous hp hB''))
      (zpow_nonneg hR.le _)
  have hUp' : ordinaryCumulantNorm 1 R Q₀ ≤ A*z := hUp P hm hr hrR hr₁ hM V hV hVB hSta hZE
  have hBin' : ordinaryCumulantNorm 1 R Q₁ ≤ B*D*(a^2+a*y+(r/R)^2*y^2) := by
    have h := hBinary hr hrR hD Y K' hY hK' hYE (fun w ↦ hKE (w 0)) (hKnorm hm hr hr₁)
    dsimp only at h
    rw [hMass] at h
    exact h
  have hPos (k : ℕ) (g : (Fin (2*k-1) → UnitTorus) → ℂ) : 0 ≤ ordinaryCumulantNorm k r g :=
    mul_nonneg (zpow_nonneg hr.le _) (integral_nonneg fun w ↦
      mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 w)) (norm_nonneg _))
  have hz : 0 ≤ z := hPos 2 _
  have hy : 0 ≤ y := hPos 1 _
  have ha : 0 ≤ a := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  refine hTri.trans ((add_le_add hUp' hBin').trans ?_)
  calc
    _ ≤ (A+B*D)*z+(A+B*D)*(a^2+a*y+(r/R)^2*y^2) := add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hB hD)) hz)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))
    _ = _ := (mul_add _ _ _).symm

end FixedMass
