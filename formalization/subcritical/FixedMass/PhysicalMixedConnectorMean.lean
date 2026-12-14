import FixedMass.PhysicalPairGeneratorSpatial
import FixedMass.PhysicalMixedConnectorAnchor
import FixedMass.StationaryPairProductMass
import FixedMass.PhysicalBinaryMassIdentity

/-! The exact zero-mode product and anchored mixed covariance in a
pair of actual operators joined by the cutoff heat generator. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2800000 in
theorem physicalJoinedOperator_expected_constantMode_eq_mixedCovariance {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ α M : ℝ} (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2) (s : ℝ) (hM : 0 ≤ M)
    (A B : Ω → UnitTorusOperator)
    (hA : ∀ f, Measurable (fun ω ↦ A ω f)) (hB : ∀ f, Measurable (fun ω ↦ B ω f))
    (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let H := cutoffHeatLog m hr s
    let K := physicalResidualConnector m α τ
    let Z : Fin 2 → Ω → UnitTorusOperator := ![A,B]
    let e := torusOperatorFourierBasis 1 0
    let a := ∫ ω,kernelPair (A ω) e e ∂P
    let b := ∫ ω,kernelPair (B ω) e e ∂P
    (∀ a x, physicalHeatCumulant P ht Z ((a+·) ∘ x) = physicalHeatCumulant P ht Z x) →
    (∀ a (z : UnitTorus × UnitTorus),
      (∫ ω,physicalHeatSmoothedKernel ht (A ω) (a+z.1,a+z.2) ∂P) =
        ∫ ω,physicalHeatSmoothedKernel ht (A ω) z ∂P) →
    (∀ a (z : UnitTorus × UnitTorus),
      (∫ ω,physicalHeatSmoothedKernel ht (B ω) (a+z.1,a+z.2) ∂P) =
        ∫ ω,physicalHeatSmoothedKernel ht (B ω) z ∂P) →
    (∫ ω,kernelPair (A ω*H*B ω) e e ∂P) =
      ((2*τ*Real.exp (-(τ*m)) : ℝ) : ℂ)*(a*b) +
        ∫ z, K (z 0-z 1)*physicalRelativeCumulant P ht Z coarseCovarianceOrder z := by
  intro τ ht H K Z e a b hZ hAS hBS
  let T := UnitTorus
  let X := T × T
  let ν : Measure X := (volume : Measure T).prod volume
  letI : IsProbabilityMeasure (volume : Measure T) := ⟨by rw [torusVolume4]; norm_num⟩
  let F (z : X) := ∫ ω,physicalHeatSmoothedKernel ht (A ω) z ∂P
  let G (z : X) := ∫ ω,physicalHeatSmoothedKernel ht (B ω) z ∂P
  have hZm (i : Fin 2) (f : UnitTorusL2) : Measurable (fun ω ↦ Z i ω f) := by
    fin_cases i
    · exact hA f
    · exact hB f
  have hZb (i : Fin 2) (ω : Ω) : ‖Z i ω‖ ≤ M := by
    fin_cases i
    · exact hAb ω
    · exact hBb ω
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα' (cutoffTime_pos hr s))))
  obtain ⟨D,hD⟩ := (isCompact_range hK.norm).bddAbove
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD (mem_range_self 0))
  have hKb (x : T) : ‖K x‖ ≤ D := hD (mem_range_self x)
  let L (x : Fin 2 × Bool → T) := F (x (0,false),x (0,true))*G (x (1,false),x (1,true))
  let Q := physicalHeatCumulant P ht Z
  have hQ (x : Fin 2 × Bool → T) : (∫ ω,
      physicalHeatSmoothedKernel ht (A ω) (x (0,false),x (0,true)) *
        physicalHeatSmoothedKernel ht (B ω) (x (1,false),x (1,true)) ∂P) = Q x+L x := by
    unfold Q physicalHeatCumulant
    rw [uvOrderedCumulant_two]
    change _ = _ - _ + _
    dsimp only [L,F,G,Z,Matrix.cons_val_zero,Matrix.cons_val_one]
    abel
  obtain ⟨C,hC,hCB⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hMB {V : Ω → UnitTorusOperator} (hVb : ∀ ω, ‖V ω‖ ≤ M) (z : X) :
      ‖∫ ω,physicalHeatSmoothedKernel ht (V ω) z ∂P‖ ≤ C*M := by
    refine (norm_integral_le_of_norm_le (integrable_const (C*M)) (.of_forall fun ω ↦
      (hCB _ z).trans (mul_le_mul_of_nonneg_left (hVb ω) hC))).trans_eq ?_
    rw [integral_const,measureReal_univ_eq_one,one_smul]
  have hMm {V : Ω → UnitTorusOperator} (hVm : ∀ f, Measurable (fun ω ↦ V ω f)) :
      Measurable (fun z : X ↦ ∫ ω,physicalHeatSmoothedKernel ht (V ω) z ∂P) :=
    ((measurable_physicalHeatKernelField ht V hVm).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hMass {V : Ω → UnitTorusOperator} (hVm : ∀ f, Measurable (fun ω ↦ V ω f))
      (hVb : ∀ ω, ‖V ω‖ ≤ M) :
      (∫ z : X,∫ ω,physicalHeatSmoothedKernel ht (V ω) z ∂P ∂ν) =
        ∫ ω,kernelPair (V ω) e e ∂P := by
    have hI : Integrable (fun p : X × Ω ↦ physicalHeatSmoothedKernel ht (V p.2) p.1) (ν.prod P) :=
      (integrable_const (C*M)).mono' (measurable_physicalHeatKernelField ht V hVm).aestronglyMeasurable
        (.of_forall fun p ↦ (hCB _ _).trans (mul_le_mul_of_nonneg_left (hVb p.2) hC))
    rw [integral_integral_swap hI]
    apply integral_congr_ae
    exact .of_forall fun ω ↦ by
      change (∫ z,physicalHeatSmoothedKernel ht (V ω) z ∂(volume : Measure UnitTorus).prod volume) = _
      rw [integral_physicalHeatSmoothedKernel_eq_constant]
      simp only [e,kernelPair,torusOperatorFourierBasis_apply]
  let K' (x : Fin 2 × Bool → T) := K (x (0,true)-x (1,false))
  have hKm : Measurable K' := hK.measurable.comp
    ((measurable_pi_apply (0,true)).sub (measurable_pi_apply (1,false)))
  have hLm : Measurable L :=
    ((hMm hA).comp ((measurable_pi_apply (0,false)).prodMk (measurable_pi_apply (0,true)))).mul
      ((hMm hB).comp ((measurable_pi_apply (1,false)).prodMk (measurable_pi_apply (1,true))))
  obtain ⟨hQm,D',hQD'⟩ := physicalHeatCumulant_measurable_bounded P ht hM Z hZm hZb
  have hI₀ : Integrable (fun x ↦ K' x*Q x) :=
    (integrable_const (D*D')).mono' (hKm.mul hQm).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul (hKb _) (hQD' x) (norm_nonneg _) hD₀)
  have hI₁ : Integrable (fun x ↦ K' x*L x) :=
    (integrable_const (D*((C*M)*(C*M)))).mono' (hKm.mul hLm).aestronglyMeasurable
      (.of_forall fun x ↦ by
        dsimp only [L]
        simp only [norm_mul]
        exact mul_le_mul (hKb _) (mul_le_mul (hMB hAb _) (hMB hBb _) (norm_nonneg _) (mul_nonneg hC hM))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hD₀)
  have hC₀ := integral_physicalTwoSlot_connector_eq_anchored P ht hM Z hZm hZb hZ K hK.measurable hD₀ hKb
  have hC₁ := stationaryKernel_pair_product_mass F G K (hMm hA) (hMm hB) hK.measurable
    (hMB hAb) (hMB hBb) hKb hAS hBS
  have hKmass : (∫ z,K z) = ((2*τ*Real.exp (-(τ*m)) : ℝ) : ℂ) := by
    unfold K physicalResidualConnector
    rw [integral_const_mul,integral_complex_ofReal,compactTorusHeat4_mass 1
      (smoothingResidualTime_pos hα' (cutoffTime_pos hr s)),Complex.ofReal_one,mul_one,neg_mul]
  have h := physicalJoinedOperator_expected_constantMode_eq_spatial (m := m) P hr hα hα' s hM
    A B hA hB hAb hBb
  have hLmass : (∫ x,K' x*L x) = ((2*τ*Real.exp (-(τ*m)) : ℝ) : ℂ)*(a*b) := by
    calc
      _ = ∫ x : Fin 2 × Bool → T,
          K (x (0,true)-x (1,false))*F (x (0,false),x (0,true))*G (x (1,false),x (1,true)) :=
        integral_congr_ae (.of_forall fun x ↦ (mul_assoc (K' x) _ _).symm)
      _ = (∫ z,K z)*((∫ z,F z ∂ν)*(∫ z,G z ∂ν)) := hC₁
      _ = _ := congrArg₂ (·*·) hKmass (congrArg₂ (·*·) (hMass hA hAb) (hMass hB hBb))
  calc
    _ = _ := h
    _ = ∫ x,K' x*Q x+K' x*L x := integral_congr_ae (.of_forall fun x ↦
      (congrArg (K' x*·) (hQ x)).trans (mul_add _ _ _))
    _ = (∫ x,K' x*Q x)+(∫ x,K' x*L x) := integral_add hI₀ hI₁
    _ = _ := (congrArg₂ (·+·) hC₀ hLmass).trans (add_comm _ _)

end FixedMass
