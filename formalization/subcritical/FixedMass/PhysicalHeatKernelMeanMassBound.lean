import FixedMass.PhysicalHeatCumulantMass
import FixedMass.PhysicalMarkedMiddleChain
import FixedMass.OrdinaryCumulantFlow

/-! A spatially local mean bound on the heat kernel controls the genuine
expected zero mode. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_norm_integral_kernelPair_zeroMode_le_of_local_mean {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {t r B D : ℝ} (ht : 0 < t) (hr : 0 < r) (hB : 0 ≤ B)
      (A : Ω → UnitTorusOperator) (hA : ∀ f, Measurable (fun ω => A ω f)),
      (∀ᵐ ω ∂P, ∀ z, ‖physicalHeatSmoothedKernel ht (A ω) z‖ ≤ D) →
      (∀ z : UnitTorus × UnitTorus, (∫ ω,‖physicalHeatSmoothedKernel ht (A ω) z‖ ∂P) ≤
        B*r⁻¹^4*Real.exp (-γ*(dist z.1 z.2/r))) →
      let e := torusOperatorMode 1 (0 : Grid 4)
      ‖∫ ω,kernelPair (A ω) e e ∂P‖ ≤ C*B := by
  obtain ⟨C,hC,hMass⟩ := exists_unitTorus_integral_exp_distance_le_all_scales hγ
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ t r B D ht hr hB A hA hDom hLocal e
  let T := UnitTorus × UnitTorus
  let ν : Measure T := (volume : Measure UnitTorus).prod volume
  let F (z : Ω × T) := physicalHeatSmoothedKernel ht (A z.1) z.2
  have hF : Measurable F := by
    change Measurable ((fun z : (UnitTorus × UnitTorus) × Ω => physicalHeatSmoothedKernel ht (A z.2) z.1) ∘
      (Prod.swap : Ω × T → T × Ω))
    exact (measurable_physicalHeatKernelField ht A hA).comp measurable_swap
  have hFI : Integrable F (P.prod ν) := (integrable_const D).mono' hF.aestronglyMeasurable (by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae hDom] with p hp
    exact hp p.2)
  have hPair (ω : Ω) : (∫ z,F (ω,z) ∂ν) = kernelPair (A ω) e e :=
    integral_physicalHeatSmoothedKernel_eq_constant ht (A ω)
  let w (z : T) := Real.exp (-γ*(dist z.1 z.2/r))
  have hW : Continuous w := by unfold w; fun_prop
  have hWI : Integrable w ν := hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWLe : (∫ z,w z ∂ν) ≤ C*r^4 := by
    rw [integral_prod _ hWI]
    have h := integral_mono hWI.integral_prod_left (integrable_const (C*r^4)) (fun x => hMass hr x)
    have hVol : (volume : Measure UnitTorus) univ = 1 := by rw [torusVolume4]; norm_num
    simpa only [integral_const,Measure.real,hVol,ENNReal.toReal_one,one_smul] using h
  have hFI' : Integrable (fun z : T × Ω => F (z.2,z.1)) (ν.prod P) := hFI.swap
  have hMeanEq : (∫ ω,kernelPair (A ω) e e ∂P) = ∫ z,∫ ω,F (ω,z) ∂P ∂ν :=
    (integral_congr_ae (.of_forall hPair)).symm.trans (integral_integral_swap hFI)
  rw [hMeanEq]
  calc
    _ ≤ ∫ z,∫ ω,‖F (ω,z)‖ ∂P ∂ν :=
      (norm_integral_le_integral_norm _).trans (integral_mono hFI'.integral_prod_left.norm
        hFI'.norm.integral_prod_left (fun z => norm_integral_le_integral_norm _))
    _ ≤ ∫ z,(B*r⁻¹^4)*w z ∂ν := integral_mono hFI'.norm.integral_prod_left (hWI.const_mul _)
      (fun z => hLocal z)
    _ = (B*r⁻¹^4)*(∫ z,w z ∂ν) := integral_const_mul _ _
    _ ≤ (B*r⁻¹^4)*(C*r^4) := mul_le_mul_of_nonneg_left hWLe (by positivity)
    _ = _ := by field_simp [hr.ne'] <;> ring

end FixedMass
