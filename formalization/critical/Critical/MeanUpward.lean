import FixedMass.PhysicalProjectedMeanSource

/-! Generalize the fixed-mass projected mean estimates to the anisotropic
connector. Only the contracted source has to be even. In particular no
reflection symmetry of the mollifier or the four-point law is assumed. -/

open Function MeasureTheory PAM4D FixedMass Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace Critical.Shield.Alarm.Mass.Force

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem project_mean_up {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Type} [Fintype I] {r B : ℝ}, 0 < r → 0 ≤ B →
      ∀ (K : UnitTorus → ℂ), Measurable K → (∀ x, ‖K x‖ ≤ B*r⁻¹^2) →
      ∀ (e : Fin 2 ≃ I) (e' : Fin 4 ≃ Option (Option I))
        (F : (Option (Option I) → UnitTorus) → ℂ),
        Continuous F → (∀ a x, F (fun j ↦ a+x j) = F x) →
        ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*r^2) (wilsonEndpointRelativeProfile e
          (endpointUpwardSource F K))) ≤
        C * B * ordinaryCumulantNorm 2 r (removeCumulantDiagonal (α*r^2) (wilsonEndpointRelativeProfile e' F)) := by
  obtain ⟨A,hA,hUp⟩ := wilsonEndpointUpward_zeroMass_anchoredNorm_le 8 1 hα
  refine ⟨A,hA,?_⟩
  intro I _ r B hr hB K hK hb e e' F hF hFS
  let t := α*r^2
  let c := B*r⁻¹^2
  let H := wilsonRelativeZeroMass t (wilsonEndpointRelativeProfile e (endpointUpwardSource F K))
  let Z := wilsonRelativeZeroMass t (wilsonEndpointRelativeProfile e' F)
  have ht : 0 < t := mul_pos hα (sq_pos_of_pos hr)
  have hc : 0 ≤ c := mul_nonneg hB (sq_nonneg _)
  have hH : Continuous H := wilsonRelativeZeroMass_continuous ht
    (wilsonEndpointRelativeProfile_continuous e (endpointUpwardSource_continuous F K hF hK hc hb))
  have hZ : Continuous Z := wilsonRelativeZeroMass_continuous ht
    (wilsonEndpointRelativeProfile_continuous e' hF)
  have h := hUp (I := I) (n := 1) (m := 3) le_rfl (L := 1) hr e e' F K hF hFS hK c hc hb
  change endpointAnchoredNorm r 8 (wilsonRelativeLift H) ≤
    (ENNReal.ofReal A * ENNReal.ofReal c)*endpointAnchoredNorm r 8 (wilsonRelativeLift Z) at h
  rw [endpointAnchoredNorm_relativeLift hr 8 hH.measurable hH,
    endpointAnchoredNorm_relativeLift hr 8 hZ.measurable hZ] at h
  rw [← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul (mul_nonneg hA hc)] at h
  have hNon (n : ℕ) (G : (Fin n → UnitTorus) → ℂ) :
      0 ≤ uvWeightedL1 volume (uvScaledExteriorWeight r 8) G := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 x)) (norm_nonneg _)
  have hR : uvWeightedL1 volume (uvScaledExteriorWeight r 8) H ≤
      A*c*uvWeightedL1 volume (uvScaledExteriorWeight r 8) Z :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hA hc) (hNon 3 Z))).mp h
  change ordinaryCumulantNorm 1 r H ≤ A*B*ordinaryCumulantNorm 2 r Z
  unfold ordinaryCumulantNorm scaledCumulantNorm
  norm_num only [Nat.cast_one,Nat.cast_ofNat,show (4-2*(1:ℤ)) = 2 by decide,
    show (4-2*(2:ℤ)) = 0 by decide,zpow_ofNat,zpow_zero,one_mul]
  refine (mul_le_mul_of_nonneg_left hR (sq_nonneg r)).trans_eq ?_
  dsimp only [c]
  rw [show r^2*(A*(B*r⁻¹^2)*uvWeightedL1 volume (uvScaledExteriorWeight r 8) Z) =
      (r*r⁻¹)^2*(A*B)*(uvWeightedL1 volume (uvScaledExteriorWeight r 8) Z) by ring,
    mul_inv_cancel₀ hr.ne']
  simp only [one_pow,one_mul]
  simp [uvWeightedL1]

set_option maxHeartbeats 1300000 in
theorem transport_mean_up {α : ℝ}
    (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {r R M D : ℝ}, ∀ (hr : 0 < r), r < R → 0 ≤ M → 0 ≤ D →
      ∀ (K : UnitTorus → ℂ), Continuous K → (∀ x, ‖K x‖ ≤ D*r⁻¹^2) →
      ∀ (V : Ω → UnitTorusOperator), (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let t := α*r^2
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let Z := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      (∀ z, meanUpwardRelativeSource Z K (-z) = meanUpwardRelativeSource Z K z) →
      ordinaryCumulantNorm 1 R (removeCumulantDiagonal (α*R^2)
        (compactRelativeSmoothing4 1 (α*(R^2-r^2)) (meanUpwardRelativeSource Z K))) ≤
      C*D*ordinaryCumulantNorm 2 r (removeCumulantDiagonal t Z) := by
  obtain ⟨A,hA,hUp⟩ := project_mean_up hα
  obtain ⟨B,hB,hTrans⟩ := projectedCumulant_scaleTransport_of_exact hα 1
  refine ⟨B*A,mul_nonneg hB hA,?_⟩
  intro Ω _ P _ r R M D hr hrR hM hD K hK hKb V hV hVB t ht Z hS hZE
  let F' := physicalUpwardDaughter P ht V (0 : Fin 1)
  let e := physicalMeanEndpointOrder.symm
  let e' := taggedMeanUpwardOrder4
  let F := meanUpwardRelativeSource Z K
  have hF' : Continuous F' :=
    (continuous_physicalHeatCumulant_of_operator_bound P ht hM _ (fun _ ↦ hV) (fun _ ↦ hVB)).comp
      (continuous_pi fun j ↦ continuous_apply (upwardEndpointEquiv (0 : Fin 1) j))
  have hF'S (a : UnitTorus) (z : Option (Option (Fin 1 × Bool)) → UnitTorus) :
      F' ((a+·) ∘ z) = F' z := hS a (z ∘ upwardEndpointEquiv (0 : Fin 1))
  have he₀ : wilsonEndpointRelativeProfile e (endpointUpwardSource F' K) = F :=
    physicalMeanUpwardRelative_eq_endpoint P ht V K 0
  have he₁ : wilsonEndpointRelativeProfile e' F' = Z := by
    change (fun z ↦ physicalHeatCumulant P ht (fun _ ↦ V)
      ((Fin.cons (α := fun _ ↦ UnitTorus) 0 z ∘ taggedMeanUpwardOrder4.symm) ∘
        upwardEndpointEquiv (0 : Fin 1))) = _
    exact physicalRelativeCumulant_meanUpwardOrder_eq P ht V (0 : Fin 1)
  have hF : Continuous F := by
    rw [← he₀]
    exact wilsonEndpointRelativeProfile_continuous e (endpointUpwardSource_continuous4 F' K hF' hK)
  obtain ⟨S,hS'⟩ := (isCompact_range hF.norm).bddAbove
  have hProj := hUp hr hD K hK.measurable hKb e e' F' hF' hF'S
  rw [he₀,he₁] at hProj
  let p := 4-2*(1:ℤ)
  have hRatio : (r/R)^2*(R/r)^p = 1 := by
    dsimp only [p]
    norm_num only [show (4-2*(1:ℤ)) = 2 by decide,zpow_ofNat]
    field_simp [hr.ne',(hr.trans hrR).ne']
  have hT := hTrans hr hrR p F (compactRelativeSmoothing4 1 (α*(R^2-r^2)) F)
    hF.measurable (fun z ↦ hS' (mem_range_self z)) hZE rfl
  rw [mul_assoc B,hRatio,mul_one] at hT
  exact hT.trans ((mul_le_mul_of_nonneg_left hProj hB).trans_eq (by simp only [mul_assoc,t]))

set_option maxHeartbeats 1300000 in
theorem transport_mean_source {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {r R M D : ℝ}, ∀ (hr : 0 < r), r < R → 0 ≤ M → 0 ≤ D →
      ∀ (K : UnitTorus → ℂ), Continuous K → (∀ x, ‖K x‖ ≤ D*r⁻¹^2) →
      (∀ x, K (-x) = K x) →
      uvWeightedL1 volume (uvScaledExteriorWeight r 8)
        (fun z : Fin 1 → UnitTorus ↦ K (z 0)) ≤ D*r^2 →
      ∀ (V : Ω → UnitTorusOperator), (∀ f, Measurable (fun ω ↦ V ω f)) → (∀ ω, ‖V ω‖ ≤ M) →
      let t := α*r^2
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let Y := physicalRelativeCumulant P ht (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder
      let Z := physicalRelativeCumulant P ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder
      let a := r^2*‖physicalArityFullMass P ht V 1‖
      let y := ordinaryCumulantNorm 1 r (removeCumulantDiagonal t Y)
      let z := ordinaryCumulantNorm 2 r (removeCumulantDiagonal t Z)
      (∀ {J : Type} [Fintype J] a x, physicalHeatCumulant P ht (fun _ : J ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : J ↦ V) x) →
      (∀ u,Y (-u) = Y u) → (∀ z, meanUpwardRelativeSource Z K (-z) = meanUpwardRelativeSource Z K z) →
      ordinaryCumulantNorm 1 R (removeCumulantDiagonal (α*R^2)
        (compactRelativeSmoothing4 1 (α*(R^2-r^2)) (fun w ↦ meanUpwardRelativeSource Z K w +
          relativeKernelConvolution (relativeKernelConvolution Y (fun u ↦ K (u 0))) Y w))) ≤
        C*D*(z+(a^2+a*y+(r/R)^2*y^2)) := by
  obtain ⟨A,hA,hUp⟩ := transport_mean_up hα
  obtain ⟨B,hB,hBinary⟩ := exists_meanProjectedBinary_transport_le hα
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro Ω _ P _ r R M D hr hrR hM hD K hK hKb hKE hKnorm V hV hVB t ht Y Z a y z hSta hYE hZE
  let d := α*(R^2-r^2)
  let K' (z : Fin 1 → UnitTorus) := K (z 0)
  let U := meanUpwardRelativeSource Z K
  let B' := relativeKernelConvolution (relativeKernelConvolution Y K') Y
  have hR : 0 < R := hr.trans hrR
  have hd : 0 < d := mul_pos hα (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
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
  have hUp' : ordinaryCumulantNorm 1 R Q₀ ≤ A*D*z := hUp P hr hrR hM hD K hK hKb V hV hVB hSta hZE
  have hBin' : ordinaryCumulantNorm 1 R Q₁ ≤ B*D*(a^2+a*y+(r/R)^2*y^2) := by
    have h := hBinary hr hrR hD Y K' hY hK' hYE (fun w ↦ hKE (w 0)) hKnorm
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
  rw [add_mul A B D]
  calc
    _ ≤ (A*D+B*D)*z+(A*D+B*D)*(a^2+a*y+(r/R)^2*y^2) := add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hB hD)) hz)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hA hD)) (by positivity))
    _ = _ := (mul_add _ _ _).symm

end Critical.Shield.Alarm.Mass.Force
