import FixedMass.PhysicalRareTensorMeanBand
import FixedMass.PhysicalPointMeanOrdinaryBand
import FixedMass.PhysicalCoarseHeatTests

/-! The mean of the rare tested kernel is controlled by the true
zeroth mode and projected first cumulant on its ordinary prefix. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 3500 in
theorem exists_abs_physicalRareTensor_mean_of_true_ordinary_bands
    {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r₀ ε Bclamp r A B A₀ D : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBc : 0 ≤ Bclamp)
      (hr : 0 < r) [Fact (0 < (1:ℝ)/r)] (hA : 0 ≤ A) (hB : 0 ≤ B)
      (strength counterterm L s : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
      (f k : C(UnitTorus, ℝ)) (hf : ∀ x, ‖f x‖ ≤ (A/r)*coarsePolynomialWeight r x)
      (hk : ∀ x, ‖k x‖ ≤ (B/r)*coarsePolynomialWeight r x),
    let b := Real.exp s*r₀
    let hb := mul_pos (Real.exp_pos s) hr₀
    let hθ := mul_pos hα (sq_pos_of_pos hb)
    let μ := physicalScreeningProductLaw P L q
    let init := clampedScreeningInitial hBc strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm init q
    let Uraw := physicalScreeningOnProduct m hm init q
    let G := cutoffGreen m (b^2) hm (pow_pos hb 2)
    let V := effectivePotential G ∘ U.operator
    let Vraw := effectivePotential G ∘ Uraw.operator
    let F := physicalRelativeCumulant μ hθ (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder
    let Ψ := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) (fun _ ↦ f) (fun _ ↦ k)
      (fun _ ↦ α*b^2) (fun _ ↦ α*b^2) (fun _ ↦ hθ.le) (fun _ ↦ hθ.le)
    (∀ p, physicalScreeningGapAt m hm hb δ (U.operator p)) →
    |physicalNormalizedMean P L m hm r₀ hBc strength ε (φ.sample W ε) (φ.measurable_sample W ε)
      q (unitTorusConstantDomain : UnitTorusL2) (counterterm,s)| ≤ A₀ →
    ordinaryCumulantNorm 1 b (removeCumulantDiagonal (α*b^2) F) ≤ D →
    |∫ p, Ψ (Vraw p) ∂μ| ≤ C*A*B*(r/b)^2*(K*A₀+D) := by
  obtain ⟨C,hC,hBound⟩ := exists_abs_physicalRareTensor_mean_le_of_ordinary_band
  obtain ⟨K,hK,hProjBound⟩ := scaledCumulantNorm_le_diagonal_add_remainder (L := 1) (n := 1) hα
  refine ⟨C,K,hC,hK,?_⟩
  intro Ω _ P _ φ W r₀ ε Bclamp r A B A₀ D hr₀ hε hBc hr _ hA hB strength counterterm L s n q f k hf hk
    b hb hθ μ init U Uraw G V Vraw F Ψ hGap hMean hProj
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let M := Uraw.bound+Uraw.bound^2*(δ/b^2)⁻¹
  have hM : 0 ≤ M := add_nonneg Uraw.bound_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
  have hV (w : UnitTorusL2) : Measurable (fun p ↦ V p w) :=
    (U.measurable_effectiveAction m (b^2) hm (pow_pos hb 2) w).fst
  have hVraw (w : UnitTorusL2) : Measurable (fun p ↦ Vraw p w) :=
    (Uraw.measurable_effectiveAction m (b^2) hm (pow_pos hb 2) w).fst
  have hVeq : V = Vraw ∘ validScreeningSample := by
    funext p
    change effectivePotential G (U.operator p) = _
    rw [physicalScreeningValidOnProduct_operator]
    rfl
  have hS (a : UnitTorus) (z : Fin 1 × Bool → UnitTorus) :
      physicalHeatCumulant μ hθ (fun _ : Fin 1 ↦ Vraw) ((a+·) ∘ z) =
        physicalHeatCumulant μ hθ (fun _ : Fin 1 ↦ Vraw) z :=
    physicalEffectiveCumulant_translate hθ φ W m (b^2) hm (pow_pos hb 2) hBc hε
      strength counterterm L q (fun _ : Fin 1 ↦ false) z a
  have hF (z : Fin 1 → UnitTorus) :
      F z = physicalRelativeCumulant μ hθ (fun _ : Fin 1 ↦ Vraw) physicalMeanEndpointOrder z := by
    dsimp only [F,physicalRelativeCumulant]
    rw [hVeq,physicalHeatCumulant_comp_validScreeningSample P L q hθ (fun _ : Fin 1 ↦ Vraw)]
  have hStat (x y : UnitTorus) :
      (∫ p,physicalHeatSmoothedKernel hθ (Vraw p) (x,y) ∂μ) =
      ∫ p,physicalHeatSmoothedKernel hθ (Vraw p) (0,y-x) ∂μ := by
    let z (i : Fin 1 × Bool) : UnitTorus := if i.2 then y-x else 0
    have h := hS x z
    unfold physicalHeatCumulant at h
    simpa only [uvOrderedCumulant_fin_one,z,comp_apply,Bool.false_eq_true,if_false,if_true,
      add_zero,add_sub_cancel] using h
  have hRawGap : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm hb δ (Uraw.operator p) := by
    filter_upwards [ae_validScreeningSample_eq P L q] with p hp
    have h := hGap p
    change physicalScreeningGapAt m hm hb δ ((physicalScreeningValidOnProduct hm init q).operator p) at h
    rw [physicalScreeningValidOnProduct_operator] at h
    simpa only [hp,id_eq] using h
  have hRawBound : ∀ᵐ p ∂μ, ‖Vraw p‖ ≤ M := hRawGap.mono fun p hp ↦ by
    have h := (effective_fields_norm_le hm (pow_pos hb 2) (div_pos hδ (sq_pos_of_pos hb)) (Uraw.operator p)
      (Uraw.operator_inner_symmetric p) hp).1
    exact h.trans (add_le_add (Uraw.operator_norm_le p) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (Uraw.operator_norm_le p) _) (by positivity)))
  have hSta (a : UnitTorus) (z : Fin 1 × Bool → UnitTorus) :
      physicalHeatCumulant μ hθ (fun _ : Fin 1 ↦ V) ((a+·) ∘ z) =
        physicalHeatCumulant μ hθ (fun _ : Fin 1 ↦ V) z := by
    rw [hVeq,physicalHeatCumulant_comp_validScreeningSample P L q hθ (fun _ : Fin 1 ↦ Vraw)]
    exact hS a z
  have hbValid (p : Ω × (Fin n → UnitTorusCandidate)) :
      ‖V p‖ ≤ U.bound+U.bound^2*(δ/b^2)⁻¹ := by
    have h := (effective_fields_norm_le hm (pow_pos hb 2) (div_pos hδ (sq_pos_of_pos hb)) (U.operator p)
      (U.operator_inner_symmetric p) (hGap p)).1
    exact h.trans (add_le_add (U.operator_norm_le p) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le p) _) (by positivity)))
  have hCont : Continuous (physicalHeatCumulant μ hθ (fun _ : Fin 1 ↦ V)) :=
    continuous_physicalHeatCumulant_of_operator_bound μ hθ (by positivity) _
      (fun _ ↦ hV) (fun _ ↦ hbValid)
  have hFInt : Integrable F :=
    (wilsonEndpointRelativeProfile_continuous physicalMeanEndpointOrder.symm hCont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hMass : (∫ z,F z) = physicalArityFullMass μ hθ V 1 := by
    have h := wilsonEndpointRelativeMass_eq_global physicalMeanEndpointOrder.symm
      (physicalHeatCumulant μ hθ (fun _ : Fin 1 ↦ V)) hCont hSta
    simpa only [one_pow,one_smul,F,physicalArityFullMass] using h
  have hPath : ordinaryEffectivePath hm r₀ U.operator s = V :=
    ordinaryEffectivePath_eq_atRadius hm hr₀ hb U.operator s rfl
  have hMass' : b^2*‖physicalArityFullMass μ hθ V 1‖ ≤ A₀ := by
    have h := physicalArityFullMass_one_scaled_norm_eq_physicalNormalizedMean φ W hm hr₀ hθ hδ hBc
      strength counterterm L s q hGap
    rw [hPath,← unitTorusConstantDomain_coe_eq_fourierBasis] at h
    exact h.le.trans hMean
  have hProfile : ordinaryCumulantNorm 1 b F ≤ K*A₀+D := by
    have h := hProjBound hb 2 F hFInt
    rw [hMass,zpow_ofNat] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hMass' hK) hProj)
  let ψ := physicalCoarseTensorTest (fun _ : Unit ↦ 1) (fun _ ↦ f) (fun _ ↦ k)
  have hPair (p : Ω × (Fin n → UnitTorusCandidate)) :
      Ψ (Vraw p) = physicalFullKernelCellPairing hθ Vraw ψ univ p := by
    have h := physicalFullKernelCellPairing_residualTensor_eq_operator hθ Vraw (fun _ : Unit ↦ 1)
      (fun _ ↦ f) (fun _ ↦ k) (fun _ ↦ α*b^2) (fun _ ↦ α*b^2) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) p
    simpa only [b,Ψ,ψ,physicalMixedHeatTensorFunctional_apply,physicalResidualTensorTest,sub_self,
      unitCoarseResidualHeatTest,dif_neg (lt_irrefl (0:ℝ))] using h.symm
  have hBound' := hBound μ hθ hb hr hM hA hB Vraw hVraw hRawBound f k hf hk hStat
  rw [← funext hF] at hBound'
  simp_rw [hPair]
  exact hBound'.trans (mul_le_mul_of_nonneg_left hProfile (by positivity))

end FixedMass
