import FixedMass.PhysicalMarkedProjectedMeanPair
import FixedMass.PhysicalMarkedInitialProjection
import FixedMass.PhysicalMeanGeneratorSpatial

/-! The physical expected marked operator, tested against two L²
functions, is controlled by its projected spatial mean. Its coefficient
is exactly the expected zero Fourier mode. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ComplexConjugate InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem integral_expectedHeatKernel_anchor_eq_zeroMode {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {t B : ℝ} (ht : 0 < t)
    (A : Ω → UnitTorusOperator) (hA : ∀ f, Measurable (fun ω => A ω f))
    (hB : ∀ᵐ ω ∂P, ∀ z, ‖physicalHeatSmoothedKernel ht (A ω) z‖ ≤ B)
    (hSta : ∀ a (z : UnitTorus × UnitTorus),
      (∫ ω,physicalHeatSmoothedKernel ht (A ω) (a+z.1,a+z.2) ∂P) =
        ∫ ω,physicalHeatSmoothedKernel ht (A ω) z ∂P) :
    (∫ y : UnitTorus,∫ ω,physicalHeatSmoothedKernel ht (A ω) (0,y) ∂P) =
      ∫ ω,kernelPair (A ω) (torusOperatorMode 1 (0:Grid 4)) (torusOperatorMode 1 (0:Grid 4)) ∂P := by
  let Z := UnitTorus × UnitTorus
  let ν : Measure Z := (volume : Measure UnitTorus).prod volume
  let F (z : Z × Ω) := physicalHeatSmoothedKernel ht (A z.2) z.1
  let G (z : Z) := ∫ ω,F (z,ω) ∂P
  have hF : Measurable F := measurable_physicalHeatKernelField ht A hA
  have hFI : Integrable F (ν.prod P) := (integrable_const B).mono' hF.aestronglyMeasurable (by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := P)).ae hB] with q hq
    exact hq q.1)
  have hG : Measurable G := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hGB (z : Z) : ‖G z‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (hB.mono fun ω hω => hω z)
    simpa only [measureReal_univ_eq_one,mul_one] using h
  have hAnchor := (stationaryKernel_pair_section_mass G hG hGB hSta 0).2
  change (∫ y : UnitTorus,G (0,y)) = _
  refine hAnchor.trans ((integral_integral_swap hFI).trans ?_)
  exact integral_congr_ae (.of_forall fun ω => integral_physicalHeatSmoothedKernel_eq_constant ht (A ω))

set_option maxHeartbeats 2800000 in
theorem integral_expectedHeatKernel_pair_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {t B : ℝ} (ht : 0 < t)
    (A : Ω → UnitTorusOperator) (hA : ∀ f, Measurable (fun ω => A ω f))
    (hB : ∀ᵐ ω ∂P, ∀ z, ‖physicalHeatSmoothedKernel ht (A ω) z‖ ≤ B)
    (u v : UnitTorusL2) :
    (∫ z : UnitTorus × UnitTorus,
      conj (v z.1)*(∫ ω,physicalHeatSmoothedKernel ht (A ω) z ∂P)*u z.2 ∂((volume : Measure UnitTorus).prod volume)) =
      ∫ ω,kernelPair (A ω) (torusFourierHeat t ht.le v) (torusFourierHeat t ht.le u) ∂P := by
  let Z := UnitTorus × UnitTorus
  let ν : Measure Z := (volume : Measure UnitTorus).prod volume
  let F (z : Z × Ω) := physicalHeatSmoothedKernel ht (A z.2) z.1
  let Q (z : Z × Ω) := conj (v z.1.1)*F z*u z.1.2
  let w (z : Z) := ‖v z.1‖*‖u z.2‖
  have hF : Measurable F := measurable_physicalHeatKernelField ht A hA
  have hv := (Lp.stronglyMeasurable v).measurable
  have hu := (Lp.stronglyMeasurable u).measurable
  have hQ : Measurable Q := ((Complex.continuous_conj.measurable.comp
    (hv.comp (measurable_fst.comp measurable_fst))).mul hF).mul (hu.comp (measurable_snd.comp measurable_fst))
  have hvi : Integrable (fun x : UnitTorus => ‖v x‖) := by
    have h := (Lp.memLp v).norm.integrable_mul
      (memLp_const (μ := (volume : Measure UnitTorus)) (p := 2) (1:ℝ))
    change Integrable (fun x : UnitTorus => ‖v x‖ * (1:ℝ)) at h
    simpa only [mul_one] using h
  have hui : Integrable (fun x : UnitTorus => ‖u x‖) := by
    have h := (Lp.memLp u).norm.integrable_mul
      (memLp_const (μ := (volume : Measure UnitTorus)) (p := 2) (1:ℝ))
    change Integrable (fun x : UnitTorus => ‖u x‖ * (1:ℝ)) at h
    simpa only [mul_one] using h
  have hwi : Integrable w ν := hvi.mul_prod hui
  have hwi' : Integrable (fun z : Z × Ω => w z.1) (ν.prod P) := by
    simpa only [mul_one] using hwi.mul_prod (integrable_const (1:ℝ) (μ := P))
  have hQI : Integrable Q (ν.prod P) := (hwi'.const_mul B).mono' hQ.aestronglyMeasurable (by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν) (ν := P)).ae hB] with z hz
    dsimp only [Q,w]
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hz z.1) (norm_nonneg _)) (norm_nonneg _)).trans_eq
      (by ring))
  have hMean (z : Z) : (∫ ω,Q (z,ω) ∂P) = conj (v z.1)*(∫ ω,F (z,ω) ∂P)*u z.2 := by
    dsimp only [Q]
    rw [integral_mul_const,integral_const_mul]
  have hPair (ω : Ω) : (∫ z,Q (z,ω) ∂ν) =
      kernelPair (A ω) (torusFourierHeat t ht.le v) (torusFourierHeat t ht.le u) := by
    obtain ⟨C,hC,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
    have hQm : Measurable (fun z : Z => Q (z,ω)) :=
      hQ.comp (show Measurable (fun z : Z => (z,ω)) from measurable_id.prodMk measurable_const)
    have hQω : Integrable (fun z : Z => Q (z,ω)) ν :=
      (hwi.const_mul (C*‖A ω‖)).mono' hQm.aestronglyMeasurable (.of_forall fun z => by
        dsimp only [Q,w,F]
        rw [norm_mul,norm_mul,Complex.norm_conj]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKer (A ω) z) (norm_nonneg _)) (norm_nonneg _)).trans_eq
          (by ring))
    rw [integral_prod _ hQω,kernelPair,torusFourierHeat_inner_symmetric ht.le,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [physicalHeatSmoothedKernel_is_integral_kernel ht (A ω) u] with x hx
    simp only [RCLike.inner_apply]
    rw [mul_comm _ ((starRingEnd ℂ) (v x)),← hx,← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun y => by dsimp only [Q,F]; ring
  calc
    _ = ∫ z,∫ ω,Q (z,ω) ∂P ∂ν := integral_congr_ae (.of_forall fun z => (hMean z).symm)
    _ = ∫ ω,∫ z,Q (z,ω) ∂ν ∂P := integral_integral_swap hQI
    _ = _ := integral_congr_ae (.of_forall hPair)

end FixedMass
