import FixedMass.PhysicalNonlinearSpatialWeight
import FixedMass.NonlinearUnboundedSpatialMoments
import FixedMass.PhysicalCoarseMeshAmplitude

/-! Tested source-cell moments of an inverse-sixth scale kernel on the physical torus. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def nonlinearSpatialCellMeasure (ρ : ℝ) (S : Set UnitTorus) :
    Measure (UnitTorus × UnitTorus) :=
  (((volume : Measure UnitTorus).prod volume).restrict (S ×ˢ univ)).withDensity
    (fun p ↦ ENNReal.ofReal (physicalNonlinearWeight ρ (dist p.1 p.2)))

set_option maxHeartbeats 1300000 in
private theorem nonlinearSpatialCellMeasure_finite {ρ : ℝ} (hρ : 0 < ρ) (S : Set UnitTorus) :
    IsFiniteMeasure (nonlinearSpatialCellMeasure ρ S) := by
  have hC := isCompact_range (continuous_physicalNonlinearWeight_dist hρ)
  obtain ⟨B,hB⟩ := hC.bddAbove
  apply isFiniteMeasure_withDensity
  have h := lintegral_mono (μ := (((volume : Measure UnitTorus).prod volume).restrict (S ×ˢ univ)))
    (g := fun _ ↦ ENNReal.ofReal B) (fun p ↦ ENNReal.ofReal_le_ofReal (hB (mem_range_self p)))
  rw [lintegral_const] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h

private theorem integral_nonlinearSpatialCellMeasure {ρ : ℝ} (hρ : 0 < ρ) (S : Set UnitTorus)
    (F : UnitTorus × UnitTorus → ℝ) :
    (∫ p, F p ∂nonlinearSpatialCellMeasure ρ S) =
      ∫ p in S ×ˢ univ, physicalNonlinearWeight ρ (dist p.1 p.2)*F p ∂(volume : Measure UnitTorus).prod volume := by
  rw [nonlinearSpatialCellMeasure,integral_withDensity_eq_integral_toReal_smul
    (continuous_physicalNonlinearWeight_dist hρ).measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (physicalNonlinearWeight_nonneg _ _),smul_eq_mul]

set_option maxHeartbeats 1300000 in
private theorem exists_nonlinearSpatialCellMeasure_mass_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ρ : ℝ} [Fact (0 < (1 : ℝ)/ρ)] (hρ : 0 < ρ)
      (S : Set UnitTorus), MeasurableSet S → (volume : Measure UnitTorus).real S ≤ ρ^4 →
      (nonlinearSpatialCellMeasure ρ S).real univ ≤ B*ρ^8 := by
  obtain ⟨B,hB,hI⟩ := exists_integral_physicalNonlinearWeight_le
  refine ⟨B,hB,?_⟩
  intro ρ _ hρ S hS hSVolume
  let ν := nonlinearSpatialCellMeasure ρ S
  letI : IsFiniteMeasure ν := nonlinearSpatialCellMeasure_finite hρ S
  let F (p : UnitTorus × UnitTorus) := physicalNonlinearWeight ρ (dist p.1 p.2)
  have hMass := integral_nonlinearSpatialCellMeasure hρ S (fun _ ↦ (1:ℝ))
  simp only [integral_const,smul_eq_mul,mul_one] at hMass
  rw [hMass,← Measure.restrict_prod_eq_prod_univ]
  have hFI : Integrable F (((volume : Measure UnitTorus).restrict S).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ((continuous_physicalNonlinearWeight_dist hρ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  rw [integral_prod F hFI]
  have hCell : (∫ x in S, ∫ y, F (x,y)) ≤ ∫ _ in S, B*ρ^4 :=
    integral_mono hFI.integral_prod_left (integrable_const _) (hI hρ)
  rw [setIntegral_const,smul_eq_mul] at hCell
  exact hCell.trans ((mul_le_mul_of_nonneg_right hSVolume (by positivity)).trans_eq (by ring))

def physicalKernelSourceCellPairing {Ω : Type*}
    (K : (UnitTorus × UnitTorus) × Ω → ℝ)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (ω : Ω) : ℝ :=
  ∫ p in S ×ˢ univ, ψ p * K (p,ω) ∂(volume : Measure UnitTorus).prod volume

theorem measurable_physicalKernelSourceCellPairing {Ω : Type*} [MeasurableSpace Ω]
    (K : (UnitTorus × UnitTorus) × Ω → ℝ) (hK : Measurable K)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) :
    Measurable (physicalKernelSourceCellPairing K ψ S) :=
  ((ψ.continuous.measurable.comp measurable_fst).mul hK).stronglyMeasurable.integral_prod_left'
    (μ := ((volume : Measure UnitTorus).prod volume).restrict (S ×ˢ univ)) |>.measurable

def physicalKernelScaleEnvelope {Ω : Type*} (ρ : ℝ)
    (K : (UnitTorus × UnitTorus) × Ω → ℝ) (p : (UnitTorus × UnitTorus) × Ω) : ℝ :=
  ρ^6 * (1+dist p.1.1 p.1.2/ρ)^16 * K p

theorem measurable_physicalKernelScaleEnvelope {Ω : Type*} [MeasurableSpace Ω] {ρ : ℝ}
    (hρ : 0 < ρ) (K : (UnitTorus × UnitTorus) × Ω → ℝ) (hK : Measurable K) :
    Measurable (physicalKernelScaleEnvelope ρ K) := by
  let D (p : UnitTorus × UnitTorus) := dist p.1 p.2
  have hD : Continuous D := continuous_fst.dist continuous_snd
  let f (z : ℝ) := ρ^6*(1+z/ρ)^16
  have hf : Continuous f := continuous_const.mul ((continuous_const.add (continuous_id.div_const ρ)).pow 16)
  exact ((hf.measurable.comp hD.measurable).comp measurable_fst).mul hK

set_option maxHeartbeats 2600000 in
theorem exists_integral_physicalKernelSourceCellPairing_normalized_pow_le :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {ρ r b w : ℝ} [Fact (0 < (1 : ℝ)/ρ)] (hρ : 0 < ρ) (hr : 0 < r)
      (hb : 0 ≤ b) (hw : 0 < w) (K : (UnitTorus × UnitTorus) × Ω → ℝ) (hK : Measurable K)
      (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus),
      MeasurableSet S → (volume : Measure UnitTorus).real S ≤ ρ^4 →
      (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ (b/r^2)*w) →
      ∀ {M : ℝ} (hM : 0 ≤ M) {n : ℕ}, 0 < n →
      (∀ x y, Integrable (fun ω ↦ |physicalKernelScaleEnvelope ρ K ((x,y),ω)|^n) P ∧
        (∫ ω, |physicalKernelScaleEnvelope ρ K ((x,y),ω)|^n ∂P) ≤ M^n) →
      let Z (ω : Ω) := physicalKernelSourceCellPairing K ψ S ω / ((ρ/r)^2*w)
      Integrable (fun ω ↦ |Z ω|^n) P ∧ (∫ ω, |Z ω|^n ∂P) ≤ (B₀*b*M)^n := by
  obtain ⟨B₀,hB₀,hBoundMass⟩ := exists_nonlinearSpatialCellMeasure_mass_le
  refine ⟨B₀,hB₀,?_⟩
  intro Ω _ P _ ρ r b w _ hρ hr hb hw K hK ψ S hS hSvol hψ M hM n hn hMoment Z
  let ν := nonlinearSpatialCellMeasure ρ S
  letI : IsFiniteMeasure ν := nonlinearSpatialCellMeasure_finite hρ S
  let c := (b/r^2)*w
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let F (ω : Ω) (p : UnitTorus × UnitTorus) := (S ×ˢ (univ : Set UnitTorus)).indicator
    (fun p ↦ ψ p * physicalKernelScaleEnvelope ρ K (p,ω)) p
  have hFm : Measurable (uncurry F) := by
    let R (p : (UnitTorus × UnitTorus) × Ω) :=
      physicalKernelScaleEnvelope ρ K p
    have hR : Measurable R := measurable_physicalKernelScaleEnvelope hρ K hK
    have hSwap : Measurable (Prod.swap : Ω × (UnitTorus × UnitTorus) → (UnitTorus × UnitTorus) × Ω) :=
      measurable_swap
    let A : Set (Ω × (UnitTorus × UnitTorus)) := Prod.snd ⁻¹' (S ×ˢ univ)
    have hA : MeasurableSet A := (hS.prod MeasurableSet.univ).preimage measurable_snd
    let H (p : Ω × (UnitTorus × UnitTorus)) := ψ p.2*(R ∘ Prod.swap) p
    have hH : Measurable H := (ψ.continuous.measurable.comp measurable_snd).mul (hR.comp hSwap)
    change Measurable (A.indicator H)
    exact hH.indicator hA
  have hFmom (p : UnitTorus × UnitTorus) : Integrable (fun ω ↦ |F ω p|^n) P ∧
      (∫ ω, |F ω p|^n ∂P) ≤ (c*M)^n := by
    by_cases hp : p ∈ S ×ˢ (univ : Set UnitTorus)
    · have hp' (ω : Ω) : |F ω p|^n = |ψ p|^n *
          |physicalKernelScaleEnvelope ρ K (p,ω)|^n := by
        dsimp only [F]
        rw [indicator_of_mem hp,abs_mul,mul_pow]
      simp_rw [hp']
      refine ⟨(hMoment p.1 p.2).1.const_mul _,?_⟩
      rw [integral_const_mul,mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
        (by simpa only [Real.norm_eq_abs] using hψ p.1 hp.1 p.2) n)
        (hMoment p.1 p.2).2 (integral_nonneg (fun _ ↦ pow_nonneg (abs_nonneg _) _)) (pow_nonneg hc _)
    · simp only [F,indicator_of_not_mem hp,abs_zero,zero_pow hn.ne',integrable_zero,integral_zero,true_and]
      positivity
  obtain ⟨hI,hMom⟩ := integral_abs_nonlinearWeightedSpatialAverage_pow_le_of_uniform_moments P ν F hFm
    (mul_nonneg hc hM) hn hFmom
  have hν : ν.real univ ≤ B₀*ρ^8 := hBoundMass hρ S hS hSvol
  let d := ρ⁻¹^6/((ρ/r)^2*w)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hEq (ω : Ω) : Z ω = d*(∫ p, F ω p ∂ν) := by
    rw [integral_nonlinearSpatialCellMeasure hρ S]
    have hInt : (∫ p in S ×ˢ univ, physicalNonlinearWeight ρ (dist p.1 p.2)*F ω p
        ∂(volume : Measure UnitTorus).prod volume) = ρ^6*physicalKernelSourceCellPairing K ψ S ω := by
      unfold physicalKernelSourceCellPairing
      rw [← integral_const_mul]
      refine integral_congr_ae ((ae_restrict_mem (hS.prod MeasurableSet.univ)).mono (fun p hp ↦ ?_))
      dsimp only [F,physicalKernelScaleEnvelope]
      rw [indicator_of_mem hp]
      unfold physicalNonlinearWeight
      field_simp [show 1+dist p.1 p.2/ρ ≠ 0 by positivity] <;> ring
    rw [hInt]
    dsimp only [Z,d]
    field_simp [hr.ne',hρ.ne',hw.ne'] <;> ring
  have hScaled (ω : Ω) : |Z ω|^n = d^n*|∫ p, F ω p ∂ν|^n := by
    rw [hEq,abs_mul,abs_of_nonneg hd,mul_pow]
  have hZI : Integrable (fun ω ↦ |Z ω|^n) P := (hI.const_mul (d^n)).congr (ae_of_all _ fun ω ↦ (hScaled ω).symm)
  refine ⟨hZI,?_⟩
  simp_rw [hScaled,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hMom (pow_nonneg hd _)).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν (mul_nonneg hc hM)) hd).trans_eq
    (by dsimp only [c,d]; field_simp [hr.ne',hρ.ne',hw.ne'] <;> ring)

end FixedMass
